import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.EvenObjects
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StrandSummand
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Vertex
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.WeylProjection

/-!
# Vertices of tilting modules at a level

The Temperley–Lieb vertices act between tensor products of Weyl modules, and the traces of their
theta and tetrahedral networks are closure traces of Temperley–Lieb morphisms.

## Main definitions

* `Canon.Sl2Level.vertexHom`, `Canon.Sl2Level.covertexHom`

## Main results

* `Canon.Sl2Level.catTrace_vertexHom_comp`, `Canon.Sl2Level.catTrace_tetrahedronPos`,
  `Canon.Sl2Level.catTrace_tetrahedronNeg`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

namespace TL

variable {R : Type*} [CommRing R] {δ : R} {a b c x y z : ℕ} {ha : x + y = a} {hb : y + z = b}
  {hc : x + z = c}

/-- A Jones–Wenzl idempotent absorbs itself. -/
theorem jonesWenzl_comp_self {n : ℕ} (h : IsJonesWenzl (jonesWenzl δ n)) :
    (jonesWenzl δ n).asHom ≫ (jonesWenzl δ n).asHom = (jonesWenzl δ n).asHom :=
  h.isIdempotentElem

/-- A vertex absorbs the idempotents above it. -/
theorem vertexUp_comp_tensorHom (h₁ : IsJonesWenzl (jonesWenzl δ a))
    (h₂ : IsJonesWenzl (jonesWenzl δ b)) :
    vertexUp δ x y z ha hb hc ≫ tensorHom δ (jonesWenzl δ a).asHom (jonesWenzl δ b).asHom =
      vertexUp δ x y z ha hb hc := by
  rw [vertexUp, Category.assoc, Category.assoc, tensorHom_comp, jonesWenzl_comp_self h₁,
    jonesWenzl_comp_self h₂]

/-- A reflected vertex absorbs the idempotent above it. -/
theorem vertexDown_comp_jonesWenzl (h : IsJonesWenzl (jonesWenzl δ c)) :
    vertexDown δ x y z ha hb hc ≫ (jonesWenzl δ c).asHom = vertexDown δ x y z ha hb hc := by
  rw [vertexDown, Category.assoc, Category.assoc, jonesWenzl_comp_self h]

/-- A reflected vertex absorbs the idempotents below it. -/
theorem tensorHom_comp_vertexDown (h₁ : IsJonesWenzl (jonesWenzl δ a))
    (h₂ : IsJonesWenzl (jonesWenzl δ b)) :
    tensorHom δ (jonesWenzl δ a).asHom (jonesWenzl δ b).asHom ≫ vertexDown δ x y z ha hb hc =
      vertexDown δ x y z ha hb hc := by
  rw [vertexDown, ← Category.assoc, tensorHom_comp, jonesWenzl_comp_self h₁,
    jonesWenzl_comp_self h₂]

section Pair

variable {a' b' x' y' z' : ℕ} {u v c' : ℕ}

/-- Two vertices, the upper one on the right bundle, absorb the idempotents between and above
them. -/
theorem vertexUp_comp_id_tensor_vertexUp {ha' : x' + y' = a'} {hb' : y' + z' = b'}
    {hc' : x' + z' = b} (h₁ : IsJonesWenzl (jonesWenzl δ a)) (h₂ : IsJonesWenzl (jonesWenzl δ b))
    (h₃ : IsJonesWenzl (jonesWenzl δ a')) (h₄ : IsJonesWenzl (jonesWenzl δ b')) :
    vertexUp δ x y z ha hb hc ≫ tensorHom δ (jonesWenzl δ a).asHom (jonesWenzl δ b).asHom ≫
        tensorHom δ (𝟙 _) (vertexUp δ x' y' z' ha' hb' hc') ≫
        tensorHom δ (jonesWenzl δ a).asHom
          (tensorHom δ (jonesWenzl δ a').asHom (jonesWenzl δ b').asHom) =
      vertexUp δ x y z ha hb hc ≫ tensorHom δ (𝟙 _) (vertexUp δ x' y' z' ha' hb' hc') := by
  conv_rhs => rw [← vertexUp_comp_tensorHom (ha := ha) (hb := hb) (hc := hc) h₁ h₂, Category.assoc]
  congr 1
  simp only [tensorHom_comp, Category.id_comp, Category.comp_id, jonesWenzl_comp_self h₁,
    vertexUp_comp_tensorHom h₃ h₄]

/-- Two vertices, the upper one on the left bundle, absorb the idempotents between and above
them. -/
theorem vertexUp_comp_vertexUp_tensor_id {ha' : x' + y' = a'} {hb' : y' + z' = b'}
    {hc' : x' + z' = a} (h₁ : IsJonesWenzl (jonesWenzl δ a)) (h₂ : IsJonesWenzl (jonesWenzl δ b))
    (h₃ : IsJonesWenzl (jonesWenzl δ a')) (h₄ : IsJonesWenzl (jonesWenzl δ b')) :
    vertexUp δ x y z ha hb hc ≫ tensorHom δ (jonesWenzl δ a).asHom (jonesWenzl δ b).asHom ≫
        tensorHom δ (vertexUp δ x' y' z' ha' hb' hc') (𝟙 _) ≫
        tensorHom δ (tensorHom δ (jonesWenzl δ a').asHom (jonesWenzl δ b').asHom)
          (jonesWenzl δ b).asHom =
      vertexUp δ x y z ha hb hc ≫ tensorHom δ (vertexUp δ x' y' z' ha' hb' hc') (𝟙 _) := by
  conv_rhs => rw [← vertexUp_comp_tensorHom (ha := ha) (hb := hb) (hc := hc) h₁ h₂, Category.assoc]
  congr 1
  simp only [tensorHom_comp, Category.id_comp, Category.comp_id, jonesWenzl_comp_self h₂,
    vertexUp_comp_tensorHom h₃ h₄]

/-- Two reflected vertices, the lower one on the left bundle, absorb the idempotents between and
below them. -/
theorem vertexDown_tensor_id_comp_vertexDown {ha' : x' + y' = a'} {hb' : y' + z' = b'}
    {hc' : x' + z' = a} (h₁ : IsJonesWenzl (jonesWenzl δ a)) (h₂ : IsJonesWenzl (jonesWenzl δ b))
    (h₃ : IsJonesWenzl (jonesWenzl δ a')) (h₄ : IsJonesWenzl (jonesWenzl δ b')) :
    tensorHom δ (tensorHom δ (jonesWenzl δ a').asHom (jonesWenzl δ b').asHom)
          (jonesWenzl δ b).asHom ≫
        tensorHom δ (vertexDown δ x' y' z' ha' hb' hc') (𝟙 _) ≫
        tensorHom δ (jonesWenzl δ a).asHom (jonesWenzl δ b).asHom ≫ vertexDown δ x y z ha hb hc =
      tensorHom δ (vertexDown δ x' y' z' ha' hb' hc') (𝟙 _) ≫ vertexDown δ x y z ha hb hc := by
  conv_rhs => rw [← tensorHom_comp_vertexDown (ha := ha) (hb := hb) (hc := hc) h₁ h₂]
  simp only [← Category.assoc]
  congr 1
  simp only [tensorHom_comp, Category.id_comp, Category.comp_id, jonesWenzl_comp_self h₂,
    tensorHom_comp_vertexDown h₃ h₄]

/-- Two reflected vertices, the lower one on the right bundle, absorb the idempotents between and
below them. -/
theorem id_tensor_vertexDown_comp_vertexDown {ha' : x' + y' = a'} {hb' : y' + z' = b'}
    {hc' : x' + z' = b} (h₁ : IsJonesWenzl (jonesWenzl δ a)) (h₂ : IsJonesWenzl (jonesWenzl δ b))
    (h₃ : IsJonesWenzl (jonesWenzl δ a')) (h₄ : IsJonesWenzl (jonesWenzl δ b')) :
    tensorHom δ (jonesWenzl δ a).asHom
          (tensorHom δ (jonesWenzl δ a').asHom (jonesWenzl δ b').asHom) ≫
        tensorHom δ (𝟙 _) (vertexDown δ x' y' z' ha' hb' hc') ≫
        tensorHom δ (jonesWenzl δ a).asHom (jonesWenzl δ b).asHom ≫ vertexDown δ x y z ha hb hc =
      tensorHom δ (𝟙 _) (vertexDown δ x' y' z' ha' hb' hc') ≫ vertexDown δ x y z ha hb hc := by
  conv_rhs => rw [← tensorHom_comp_vertexDown (ha := ha) (hb := hb) (hc := hc) h₁ h₂]
  simp only [← Category.assoc]
  congr 1
  simp only [tensorHom_comp, Category.id_comp, Category.comp_id, jonesWenzl_comp_self h₁,
    tensorHom_comp_vertexDown h₃ h₄]

end Pair

end TL

namespace Sl2Level

open LusztigSpecialisation NaturalPowers

variable {k : ℕ}

/-- The loop value at level `k`. -/
abbrev δ (k : ℕ) : ℂ := loop (param k)

/-- The Jones–Wenzl idempotents up to `k + 1` strands exist at level `k`. -/
theorem isJonesWenzl_level {a : ℕ} (ha : a < k + 2) :
    TL.IsJonesWenzl (TL.jonesWenzl (δ k) a) :=
  TL.isJonesWenzl_jonesWenzl_of_le
    (chebyshev_loop_ne_zero fun m hm => qNat_param_ne_zero m (by omega)) le_rfl

/-- A Weyl module as the summand of the Jones–Wenzl idempotent. -/
def weylSummand (a : ℕ) (ha : a < k + 2) : StrandSummand (weyl k a ha) a :=
  have h := exists_weylProjection (fun m hm => qNat_param_ne_zero m (by omega)) (weyl k a ha) rfl
  ⟨h.choose, h.choose_spec.choose, (TL.jonesWenzl (δ k) a).asHom, h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2⟩

/-- The vertex with `b` below and `a`, `c` above. -/
def vertexHom {a b c : ℕ} (ha : a < k + 2) (hb : b < k + 2) (hc : c < k + 2) {x y z : ℕ}
    (hx : x + y = a) (hy : y + z = c) (hz : x + z = b) :
    weyl k b hb ⟶ weyl k a ha ⊗ weyl k c hc :=
  (weylSummand b hb).hom ((weylSummand a ha).tensor (weylSummand c hc))
    (TL.vertexUp (δ k) x y z hx hy hz)

/-- The vertex with `a`, `c` below and `b` above. -/
def covertexHom {a b c : ℕ} (ha : a < k + 2) (hb : b < k + 2) (hc : c < k + 2) {x y z : ℕ}
    (hx : x + y = a) (hy : y + z = c) (hz : x + z = b) :
    weyl k a ha ⊗ weyl k c hc ⟶ weyl k b hb :=
  ((weylSummand a ha).tensor (weylSummand c hc)).hom (weylSummand b hb)
    (TL.vertexDown (δ k) x y z hx hy hz)

attribute [local instance] rankOneRightRigid rankOnePivotal

/-- The theta network. -/
theorem catTrace_vertexHom_comp {a b c : ℕ} (ha : a < k + 2) (hb : b < k + 2) (hc : c < k + 2)
    (heven : Even b) {x y z : ℕ} (hx : x + y = a) (hy : y + z = c) (hz : x + z = b) :
    catTrace (vertexHom ha hb hc hx hy hz ≫ covertexHom ha hb hc hx hy hz) =
      TL.closureTrace (TL.vertexUp (δ k) x y z hx hy hz ≫ TL.vertexDown (δ k) x y z hx hy hz) •
        𝟙 (𝟙_ (Tilting k)) := by
  rw [vertexHom, covertexHom, StrandSummand.hom_comp_hom, StrandSummand.catTrace_hom,
    heven.neg_one_pow, one_mul]
  congr 2
  show (_ ≫ TL.tensorHom _ (TL.jonesWenzl (δ k) a).asHom (TL.jonesWenzl (δ k) c).asHom ≫ _) ≫
    (TL.jonesWenzl (δ k) b).asHom = _
  rw [TL.tensorHom_comp_vertexDown (isJonesWenzl_level ha) (isJonesWenzl_level hc),
    Category.assoc, TL.vertexDown_comp_jonesWenzl (isJonesWenzl_level hb)]

section Tetrahedron

variable {a b c d e f : ℕ} (ha : a < k + 2) (hb : b < k + 2) (hc : c < k + 2) (hd : d < k + 2)
  (he : e < k + 2) (hf : f < k + 2) (heven : Even f)
  {x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ x₄ y₄ z₄ : ℕ}
  (h₁ : x₁ + y₁ = d) (h₁' : y₁ + z₁ = b) (h₁'' : x₁ + z₁ = f)
  (h₂ : x₂ + y₂ = c) (h₂' : y₂ + z₂ = a) (h₂'' : x₂ + z₂ = b)
  (h₃ : x₃ + y₃ = d) (h₃' : y₃ + z₃ = c) (h₃'' : x₃ + z₃ = e)
  (h₄ : x₄ + y₄ = e) (h₄' : y₄ + z₄ = a) (h₄'' : x₄ + z₄ = f)

include heven in
/-- The network of a positive tetrahedron. -/
theorem catTrace_tetrahedronPos :
    catTrace (vertexHom hd hf hb h₁ h₁' h₁'' ≫ weyl k d hd ◁ vertexHom hc hb ha h₂ h₂' h₂'' ≫
        (α_ (weyl k d hd) (weyl k c hc) (weyl k a ha)).inv ≫
        covertexHom hd he hc h₃ h₃' h₃'' ▷ weyl k a ha ≫ covertexHom he hf ha h₄ h₄' h₄'') =
      TL.closureTrace
        (TL.vertexUp (δ k) x₁ y₁ z₁ h₁ h₁' h₁'' ≫
          TL.tensorHom (δ k) (𝟙 (TLCat.of (δ k) d)) (TL.vertexUp (δ k) x₂ y₂ z₂ h₂ h₂' h₂'') ≫
          eqToHom (TL.of_congr (Nat.add_assoc d c a).symm) ≫
          TL.tensorHom (δ k) (TL.vertexDown (δ k) x₃ y₃ z₃ h₃ h₃' h₃'') (𝟙 (TLCat.of (δ k) a)) ≫
          TL.vertexDown (δ k) x₄ y₄ z₄ h₄ h₄' h₄'') • 𝟙 (𝟙_ (Tilting k)) := by
  set Sd := weylSummand d hd
  set Sb := weylSummand b hb
  set Sc := weylSummand c hc
  set Sa := weylSummand a ha
  set Se := weylSummand e he
  set Sf := weylSummand f hf
  rw [vertexHom, vertexHom, covertexHom, covertexHom, StrandSummand.whiskerLeft_hom Sd,
    StrandSummand.associator_inv_eq Sd Sc Sa, StrandSummand.whiskerRight_hom _ _ Sa,
    StrandSummand.hom_comp_hom, StrandSummand.hom_comp_hom, StrandSummand.hom_comp_hom,
    StrandSummand.hom_comp_hom, StrandSummand.catTrace_hom, heven.neg_one_pow, one_mul]
  congr 2
  have up := TL.vertexUp_comp_id_tensor_vertexUp (ha := h₁) (hb := h₁') (hc := h₁'') (ha' := h₂)
    (hb' := h₂') (hc' := h₂'') (isJonesWenzl_level hd) (isJonesWenzl_level hb)
    (isJonesWenzl_level hc) (isJonesWenzl_level ha)
  have down := TL.vertexDown_tensor_id_comp_vertexDown (ha := h₄) (hb := h₄') (hc := h₄'')
    (ha' := h₃) (hb' := h₃') (hc' := h₃'') (isJonesWenzl_level he) (isJonesWenzl_level ha)
    (isJonesWenzl_level hd) (isJonesWenzl_level hc)
  simp only [StrandSummand.tensor_idem, Sd, Sc, Sa, weylSummand, Category.assoc,
    TL.vertexDown_comp_jonesWenzl (isJonesWenzl_level hf)]
  rw [reassoc_of% up, down]

include heven in
/-- The network of a negative tetrahedron. -/
theorem catTrace_tetrahedronNeg :
    catTrace (vertexHom he hf ha h₄ h₄' h₄'' ≫ vertexHom hd he hc h₃ h₃' h₃'' ▷ weyl k a ha ≫
        (α_ (weyl k d hd) (weyl k c hc) (weyl k a ha)).hom ≫
        weyl k d hd ◁ covertexHom hc hb ha h₂ h₂' h₂'' ≫ covertexHom hd hf hb h₁ h₁' h₁'') =
      TL.closureTrace
        (TL.vertexUp (δ k) x₄ y₄ z₄ h₄ h₄' h₄'' ≫
          TL.tensorHom (δ k) (TL.vertexUp (δ k) x₃ y₃ z₃ h₃ h₃' h₃'') (𝟙 (TLCat.of (δ k) a)) ≫
          eqToHom (TL.of_congr (Nat.add_assoc d c a)) ≫
          TL.tensorHom (δ k) (𝟙 (TLCat.of (δ k) d)) (TL.vertexDown (δ k) x₂ y₂ z₂ h₂ h₂' h₂'') ≫
          TL.vertexDown (δ k) x₁ y₁ z₁ h₁ h₁' h₁'') • 𝟙 (𝟙_ (Tilting k)) := by
  set Sd := weylSummand d hd
  set Sb := weylSummand b hb
  set Sc := weylSummand c hc
  set Sa := weylSummand a ha
  set Se := weylSummand e he
  set Sf := weylSummand f hf
  rw [vertexHom, vertexHom, covertexHom, covertexHom, StrandSummand.whiskerRight_hom _ _ Sa,
    StrandSummand.associator_hom_eq Sd Sc Sa, StrandSummand.whiskerLeft_hom Sd,
    StrandSummand.hom_comp_hom, StrandSummand.hom_comp_hom, StrandSummand.hom_comp_hom,
    StrandSummand.hom_comp_hom, StrandSummand.catTrace_hom, heven.neg_one_pow, one_mul]
  congr 2
  have up := TL.vertexUp_comp_vertexUp_tensor_id (ha := h₄) (hb := h₄') (hc := h₄'') (ha' := h₃)
    (hb' := h₃') (hc' := h₃'') (isJonesWenzl_level he) (isJonesWenzl_level ha)
    (isJonesWenzl_level hd) (isJonesWenzl_level hc)
  have down := TL.id_tensor_vertexDown_comp_vertexDown (ha := h₁) (hb := h₁') (hc := h₁'')
    (ha' := h₂) (hb' := h₂') (hc' := h₂'') (isJonesWenzl_level hd) (isJonesWenzl_level hb)
    (isJonesWenzl_level hc) (isJonesWenzl_level ha)
  simp only [StrandSummand.tensor_idem, Sd, Sc, Sa, weylSummand, Category.assoc,
    TL.vertexDown_comp_jonesWenzl (isJonesWenzl_level hf)]
  rw [reassoc_of% up, down]

end Tetrahedron

end Sl2Level

end Canon

end
