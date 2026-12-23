/-
Composites of vertices of a family in a ribbon category.
-/
import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.MoveIdentities
import Canon.Other.Proofs.Lemmas.StateSum.Resolution

/-!
# A vertex family in a ribbon category

A morphism between a colour and a product of two colours is a multiple of the vertex, and the
identity of a product of two colours is a sum of projections through the vertices.  So composites
of two vertices are vertices times tetrahedral coefficients, and a double braiding acts on a
vertex by the ratio of the twists.

## Main results

* `Canon.RobertsDouble.IsVertexFamily.eq_smul_vertex`, `eq_smul_covertex`
* `Canon.RobertsDouble.IsVertexFamily.sum_smul_covertex_comp_vertex`
* `Canon.RobertsDouble.IsVertexFamily.vertex_recouple_pos`, `vertex_recouple_neg` and their duals
* `Canon.RobertsDouble.IsVertexFamily.vertex_comp_monodromy`
-/

noncomputable section

open CategoryTheory MonoidalCategory Module Finset

namespace Canon

open StateSum

universe v u

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The inverse of the double braiding, from `X ⊗ Y` to itself. -/
def monodromyInv (X Y : C) : X ⊗ Y ⟶ X ⊗ Y :=
  (β_ Y X).inv ≫ (β_ X Y).inv

/-- The double braiding followed by its inverse is the identity. -/
theorem monodromy_comp_monodromyInv (X Y : C) :
    ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ monodromyInv X Y = 𝟙 _ := by
  simp [monodromyInv]

end Braided

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C]

namespace RobertsDouble.IsVertexFamily

variable {r : ℕ} {q : ℂˣ} {J : Colour r → C}

section Pivotal

variable [PivotalCategory C] [IsFiniteSemisimpleSpherical ℂ C]
  {x : ∀ a b c, triangleSpace (J a) (J b) (J c)}
  {y : ∀ a b c, dualTriangleSpace (J a) (J b) (J c)} (h : IsVertexFamily q J x y)
include h

/-- The scalar of the pairing of a vertex. -/
theorem traceScalar_vertex_comp {a b c : Colour r}
    (hadm : IsAdmissibleTriple r a.1 b.1 c.1) :
    traceScalar ℂ (J b) (x a b c ≫ y a b c) = thetaCoefficient q a.1 b.1 c.1 :=
  (h.pairing a b c hadm).1

/-- The scalar trace of a vertex on its dual, for all colours. -/
theorem traceScalar_vertex_comp_eq_ite (a b c : Colour r)
    [Decidable (IsAdmissibleTriple r a.1 b.1 c.1)] :
    traceScalar ℂ (J b) (x a b c ≫ y a b c) =
      if IsAdmissibleTriple r a.1 b.1 c.1 then thetaCoefficient q a.1 b.1 c.1 else 0 := by
  split_ifs with hadm
  · exact h.traceScalar_vertex_comp hadm
  · rw [(h.eq_zero hadm).1, Limits.zero_comp, map_zero]

/-- A state of a triangle is a multiple of the vertex. -/
theorem eq_smul_vertex {a b c : Colour r} (f : J b ⟶ J a ⊗ J c) :
    f = (triangleInv r q a.1 b.1 c.1 * traceScalar ℂ (J b) (f ≫ y a b c)) • x a b c := by
  by_cases hadm : IsAdmissibleTriple r a.1 b.1 c.1
  · obtain ⟨hθ, hne⟩ := h.pairing a b c hadm
    have hx : x a b c ≠ 0 := fun e => hne (by rw [← hθ, e, map_zero, LinearMap.zero_apply])
    obtain ⟨s, rfl⟩ := exists_smul_eq_of_finrank_eq_one (h.finrank_one a b c hadm) hx f
    rw [Linear.smul_comp, map_smul, h.traceScalar_vertex_comp hadm, triangleInv, if_pos hadm,
      smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hne, mul_one]
  · have := finrank_zero_iff.1 (h.finrank_zero a b c hadm)
    exact Subsingleton.elim _ _

/-- A dual state of a triangle is a multiple of the dual vertex. -/
theorem eq_smul_covertex {a b c : Colour r} (g : J a ⊗ J c ⟶ J b) :
    g = (triangleInv r q a.1 b.1 c.1 * traceScalar ℂ (J b) (x a b c ≫ g)) • y a b c := by
  refine hom_ext_traceScalar (k := ℂ) fun u => ?_
  obtain ⟨s, rfl⟩ : ∃ s : ℂ, u = s • x a b c := ⟨_, h.eq_smul_vertex u⟩
  simp only [Linear.comp_smul, Linear.smul_comp, map_smul]
  rw [traceScalar_comp_comm, traceScalar_comp_comm (k := ℂ) (y a b c), smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  by_cases hadm : IsAdmissibleTriple r a.1 b.1 c.1
  · rw [h.traceScalar_vertex_comp hadm, triangleInv, if_pos hadm]
    have := (h.pairing a b c hadm).2
    field_simp
  · rw [(h.eq_zero hadm).1, Limits.zero_comp, Limits.zero_comp, map_zero]
    ring

/-- **Resolution** of the identity of a product of two colours through the vertices. -/
theorem sum_smul_covertex_comp_vertex (a c : Colour r) :
    ∑ b, (colorWeight q b.1 * triangleInv r q a.1 b.1 c.1) • (y a b c ≫ x a b c) =
      𝟙 (J a ⊗ J c) := by
  classical
  rw [← h.complete.sum_qdim_smul_dual_comp (J a ⊗ J c) fun b => finBasis ℂ (J b ⟶ J a ⊗ J c)]
  refine sum_congr rfl fun b _ => ?_
  rw [h.qdim_eq, mul_smul]
  congr 1
  refine hom_ext_traceScalar (k := ℂ) fun u => ?_
  simp only [Preadditive.sum_comp, map_sum, Linear.smul_comp, map_smul, smul_eq_mul]
  exact (h.sum_dual a b c (fun e e' => traceScalar ℂ (J a ⊗ J c) ((e' ≫ e) ≫ u))
    fun α β e e' => by
      simp only [Linear.smul_comp, Linear.comp_smul, map_smul, smul_smul, smul_eq_mul]).symm

/-- Two vertices, the upper on the right, recoupled. -/
theorem vertex_recouple_pos (a b c d e f : Colour r) :
    x d f b ≫ J d ◁ x c b a ≫ (α_ (J d) (J c) (J a)).inv ≫ y d e c ▷ J a =
      (triangleInv r q e.1 f.1 a.1 * tetrahedronTerm r q a.1 b.1 c.1 d.1 e.1 f.1) • x e f a := by
  refine (h.eq_smul_vertex _).trans ?_
  rw [← h.pos_eq a b c d e f, tetrahedronPos, ← traceScalar_apply]
  simp only [Category.assoc]

/-- Two vertices, the upper on the left, recoupled. -/
theorem vertex_recouple_neg (a b c d e f : Colour r) :
    x e f a ≫ x d e c ▷ J a ≫ (α_ (J d) (J c) (J a)).hom ≫ J d ◁ y c b a =
      (triangleInv r q d.1 f.1 b.1 * tetrahedronTerm r q a.1 b.1 c.1 d.1 e.1 f.1) • x d f b := by
  refine (h.eq_smul_vertex _).trans ?_
  rw [← h.neg_eq a b c d e f, tetrahedronNeg, ← traceScalar_apply]
  simp only [Category.assoc]

/-- Two dual vertices, the lower on the right, recoupled. -/
theorem covertex_recouple_pos (a b c d e f : Colour r) :
    x d e c ▷ J a ≫ (α_ (J d) (J c) (J a)).hom ≫ J d ◁ y c b a ≫ y d f b =
      (triangleInv r q e.1 f.1 a.1 * tetrahedronTerm r q a.1 b.1 c.1 d.1 e.1 f.1) • y e f a := by
  refine (h.eq_smul_covertex _).trans ?_
  rw [← h.neg_eq a b c d e f, tetrahedronNeg, ← traceScalar_apply]

/-- Two dual vertices, the lower on the left, recoupled. -/
theorem covertex_recouple_neg (a b c d e f : Colour r) :
    J d ◁ x c b a ≫ (α_ (J d) (J c) (J a)).inv ≫ y d e c ▷ J a ≫ y e f a =
      (triangleInv r q d.1 f.1 b.1 * tetrahedronTerm r q a.1 b.1 c.1 d.1 e.1 f.1) • y d f b := by
  refine (h.eq_smul_covertex _).trans ?_
  rw [← h.pos_eq a b c d e f, tetrahedronPos, ← traceScalar_apply]

/-- A trace resolved through the vertices. -/
theorem traceScalar_eq_sum {a c : Colour r} (G : J a ⊗ J c ⟶ J a ⊗ J c) :
    traceScalar ℂ _ G = ∑ b, colorWeight q b.1 * triangleInv r q a.1 b.1 c.1 *
      traceScalar ℂ (J b) (x a b c ≫ G ≫ y a b c) := by
  conv_lhs => rw [← Category.comp_id G, ← h.sum_smul_covertex_comp_vertex a c]
  simp only [Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, smul_eq_mul]
  refine sum_congr rfl fun b _ => congrArg _ ?_
  rw [← Category.assoc G, traceScalar_comp_comm]

end Pivotal

section Ribbon

variable [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical ℂ C]
  {x : ∀ a b c, triangleSpace (J a) (J b) (J c)}
  {y : ∀ a b c, dualTriangleSpace (J a) (J b) (J c)} (h : IsVertexFamily q J x y)
  {t : Colour r → ℂ} (ht : ∀ a, (RibbonCategory.twist (J a)).hom = t a • 𝟙 (J a))
include h ht

/-- The twists do not vanish. -/
theorem twist_ne_zero (a : Colour r) : t a ≠ 0 := fun e =>
  h.complete.id_ne_zero a (by
    rw [← (RibbonCategory.twist (J a)).hom_inv_id, ht, e, zero_smul, Limits.zero_comp])

/-- The double braiding acts on a vertex by the ratio of the twists. -/
theorem vertex_comp_monodromy (a b c : Colour r) :
    x a b c ≫ (β_ (J a) (J c)).hom ≫ (β_ (J c) (J a)).hom =
      (t b / (t a * t c)) • x a b c := by
  have e := RibbonCategory.twist_naturality (x a b c)
  rw [RibbonCategory.twist_tensor, ht a, ht b, ht c] at e
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.comp_smul,
    Linear.smul_comp, Category.id_comp, Category.comp_id, smul_smul] at e
  rw [mul_comm (t a) (t c), div_eq_inv_mul, mul_smul, ← e, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero (h.twist_ne_zero ht c) (h.twist_ne_zero ht a)), one_smul]

/-- The inverse double braiding acts on a vertex by the inverse ratio. -/
theorem vertex_comp_monodromyInv (a b c : Colour r) :
    x a b c ≫ monodromyInv (J a) (J c) = (t a * t c / t b) • x a b c := by
  have e := congrArg (· ≫ monodromyInv (J a) (J c)) (h.vertex_comp_monodromy ht a b c)
  simp only [Category.assoc, Linear.smul_comp] at e
  rw [← Category.assoc (β_ _ _).hom, monodromy_comp_monodromyInv, Category.comp_id] at e
  have := h.twist_ne_zero ht a
  have := h.twist_ne_zero ht b
  have := h.twist_ne_zero ht c
  conv_rhs => rw [e, smul_smul, show t a * t c / t b * (t b / (t a * t c)) = 1 by field_simp,
    one_smul]

/-- The inverse double braiding acts on a dual vertex by the inverse ratio. -/
theorem monodromyInv_comp_covertex (a b c : Colour r) :
    monodromyInv (J a) (J c) ≫ y a b c = (t a * t c / t b) • y a b c := by
  refine hom_ext_traceScalar (k := ℂ) fun u => ?_
  obtain ⟨s, rfl⟩ : ∃ s : ℂ, u = s • x a b c := ⟨_, h.eq_smul_vertex u⟩
  simp only [Linear.comp_smul, Linear.smul_comp, map_smul, Category.assoc]
  rw [← Category.assoc, traceScalar_comp_comm, ← Category.assoc, h.vertex_comp_monodromyInv ht,
    Linear.smul_comp, map_smul, traceScalar_comp_comm (k := ℂ) (y a b c)]

/-- The double braiding resolved through the vertices. -/
theorem monodromy_eq_sum (a c : Colour r) :
    (β_ (J a) (J c)).hom ≫ (β_ (J c) (J a)).hom =
      ∑ b, (colorWeight q b.1 * triangleInv r q a.1 b.1 c.1 * (t b / (t a * t c))) •
        (y a b c ≫ x a b c) := by
  conv_lhs => rw [← Category.id_comp ((β_ (J a) (J c)).hom ≫ (β_ (J c) (J a)).hom),
    ← h.sum_smul_covertex_comp_vertex a c, Preadditive.sum_comp]
  refine sum_congr rfl fun b _ => ?_
  rw [Linear.smul_comp, Category.assoc, h.vertex_comp_monodromy ht, Linear.comp_smul, smul_smul]

/-- The trace of the inverse double braiding of two colours. -/
theorem traceScalar_monodromyInv (a c : Colour r) :
    traceScalar ℂ _ (monodromyInv (J a) (J c)) =
      ∑ b, colorWeight q b.1 * triangleInv r q a.1 b.1 c.1 *
        ((t a * t c / t b) * traceScalar ℂ (J b) (x a b c ≫ y a b c)) := by
  rw [h.traceScalar_eq_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← Category.assoc, h.vertex_comp_monodromyInv ht, Linear.smul_comp, map_smul, smul_eq_mul]

end Ribbon

end RobertsDouble.IsVertexFamily

end Canon

end
