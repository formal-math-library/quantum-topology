import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Tetrahedron
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.BlockLinear
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PairingValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Unique
import Canon.Other.Proofs.QuantumInvariant.StateSum.Tetrahedron

/-!
# States of triangles as vectors on the sides of their words

A state `b ⟶ a ⊗ c` of a triangle is a vector on the word `a⁺ c⁺ b⁻` and a dual state one on the
reversed word `b⁺ c⁻ a⁻`; the nested pairing of these vectors is the trace pairing.

## Main definitions

* `Canon.FusionCode.triangleStateEquiv`: states as vectors;
* `Canon.FusionCode.triangleDual`: dual states as vectors.

## Main results

* `Canon.FusionCode.statePairing_triangle`: the pairings correspond;
* `Canon.FusionCode.evaluates_triangles_pos`, `Canon.FusionCode.evaluates_triangles_neg`: the
  vectors of the faces of a tetrahedron evaluate to its functional.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.FusionCode

open StringNet StringNet.Block

universe w' v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} (F : κ → C) (p q r : κ)

/-- The vector of a state on the word that starts with the side `p`. -/
def stateVector (x : F r ⟶ F p ⊗ F q) :
    𝟙_ C ⟶ endsObject F [(p, true), (q, true), (r, false)] :=
  rotateBlock (endObject F) [(r, false)] [(p, true), (q, true)] (stateBlock F p q r x).vector

/-- The vector of a dual state on the word that starts with the side `r`. -/
def dualVector (y : F p ⊗ F q ⟶ F r) :
    𝟙_ C ⟶ endsObject F [(r, true), (q, false), (p, false)] :=
  rotateBlock (endObject F) [(q, false), (p, false)] [(r, true)] (dualBlock F p q r y).vector

variable {F p q r}

/-- The block of a state turned. -/
theorem isRotation_stateVector (x : F r ⟶ F p ⊗ F q) :
    IsRotation (stateBlock F p q r x) ⟨_, stateVector F p q r x⟩ :=
  .rotate [(r, false)] [(p, true), (q, true)] _

/-- The block of a dual state turned. -/
theorem isRotation_dualVector (y : F p ⊗ F q ⟶ F r) :
    IsRotation (dualBlock F p q r y) ⟨_, dualVector F p q r y⟩ :=
  .rotate [(q, false), (p, false)] [(r, true)] _

/-- A vector of a dual state only depends on the objects of the sides. -/
theorem dualVector_heq {p' q' r' : κ} (hp : F p = F p') (hq : F q = F q') (hr : F r = F r')
    (y : F p ⊗ F q ⟶ F r) (y' : F p' ⊗ F q' ⟶ F r') (hy : HEq y y') :
    HEq (dualVector F p q r y) (dualVector F p' q' r' y') := by
  let Φ (a b c : C) (z : a ⊗ b ⟶ c) := dualVector ![a, b, c] 0 1 2 z
  have key : ∀ {a b c a' b' c' : C} (z : a ⊗ b ⟶ c) (z' : a' ⊗ b' ⟶ c'), a = a' → b = b' →
      c = c' → HEq z z' → HEq (Φ a b c z) (Φ a' b' c' z') := by
    rintro a b c _ _ _ z z' rfl rfl rfl hz
    cases hz
    rfl
  exact key y y' hp hq hr hy

variable [Preadditive C] {k : Type w'} [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The vector of a state is linear in it. -/
theorem stateVector_linear_comb (c d : k) (x x' : F r ⟶ F p ⊗ F q) :
    stateVector F p q r (c • x + d • x') =
      c • stateVector F p q r x + d • stateVector F p q r x' := by
  refine (congrArg (rotateBlock (endObject F) [(r, false)] [(p, true), (q, true)]) ?_).trans
    (rotateBlock_linear_comb [(r, false)] [(p, true), (q, true)] c d _ _)
  show flipCup F (r, true) ≫ padLeft F [(r, false)] (stateHom F p q r (c • x + d • x')) =
    c • (flipCup F (r, true) ≫ padLeft F [(r, false)] (stateHom F p q r x)) +
      d • (flipCup F (r, true) ≫ padLeft F [(r, false)] (stateHom F p q r x'))
  have hpad : ∀ {l s t : List (TangleEnd κ)} (u : 𝟙_ C ⟶ endsObject F (l ++ s))
      (f g : endsObject F s ⟶ endsObject F t), u ≫ padLeft F l (c • f + d • g) =
        c • (u ≫ padLeft F l f) + d • (u ≫ padLeft F l g) := by
    intro l s t u f g
    simp [padLeft]
  refine Eq.trans (congrArg (flipCup F (r, true) ≫ padLeft F [(r, false)] ·) ?_)
    (hpad (l := [(r, false)]) (flipCup F (r, true)) (stateHom F p q r x) (stateHom F p q r x'))
  show (ρ_ (F r)).hom ≫ (c • x + d • x') ≫ F p ◁ (ρ_ (F q)).inv =
    (c • ((ρ_ (F r)).hom ≫ x ≫ F p ◁ (ρ_ (F q)).inv) +
      d • ((ρ_ (F r)).hom ≫ x' ≫ F p ◁ (ρ_ (F q)).inv) : F r ⊗ 𝟙_ C ⟶ F p ⊗ F q ⊗ 𝟙_ C)
  simp

omit [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The unitors take the morphism between lines back to the state. -/
theorem unitors_comp_stateHom (x : F r ⟶ F p ⊗ F q) :
    ((ρ_ (F r)).inv ≫ (stateHom F p q r x : F r ⊗ 𝟙_ C ⟶ F p ⊗ F q ⊗ 𝟙_ C) ≫
      F p ◁ (ρ_ (F q)).hom) = x := by
  have key : ∀ {a b c : C} (u : a ⟶ b ⊗ c),
      (ρ_ a).inv ≫ ((ρ_ a).hom ≫ u ≫ b ◁ (ρ_ c).inv) ≫ b ◁ (ρ_ c).hom = u := by
    intro a b c u
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  exact key x

omit [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- A morphism between lines without its unitors gives the morphism. -/
theorem stateHom_unitors (f : F r ⊗ 𝟙_ C ⟶ F p ⊗ F q ⊗ 𝟙_ C) :
    stateHom F p q r ((ρ_ (F r)).inv ≫ f ≫ F p ◁ (ρ_ (F q)).hom) = f := by
  show (ρ_ (F r)).hom ≫ ((ρ_ (F r)).inv ≫ f ≫ F p ◁ (ρ_ (F q)).hom) ≫ F p ◁ (ρ_ (F q)).inv = f
  simp

variable (k F p q r) in
/-- States as vectors, linearly and bijectively. -/
def stateVectorEquiv :
    (F r ⟶ F p ⊗ F q) ≃ₗ[k] (𝟙_ C ⟶ endsObject F [(p, true), (q, true), (r, false)]) where
  toFun := stateVector F p q r
  map_add' x x' := by
    exact (congrArg _ (by rw [one_smul, one_smul])).trans
      ((stateVector_linear_comb (1 : k) 1 x x').trans
        (congrArg₂ (· + ·) (one_smul k _) (one_smul k _)))
  map_smul' c x := by
    exact (congrArg _ (by rw [zero_smul, add_zero])).trans
      ((stateVector_linear_comb c 0 x x).trans
        ((congrArg _ (zero_smul k _)).trans (add_zero _)))
  invFun φ := (ρ_ (F r)).inv ≫ bend (r, true) [(p, true), (q, true)]
    (rotateBlock (endObject F) [(p, true), (q, true)] [(r, false)] φ) ≫ F p ◁ (ρ_ (F q)).hom
  left_inv x := by
    show (ρ_ (F r)).inv ≫ bend (r, true) [(p, true), (q, true)]
      (rotateBlock (endObject F) [(p, true), (q, true)] [(r, false)]
        (rotateBlock (endObject F) [(r, false)] [(p, true), (q, true)] _)) ≫ _ = x
    erw [rotateBlock_rotateBlock, bend_flipCup_comp (r, true) (stateHom F p q r x)]
    exact unitors_comp_stateHom x
  right_inv φ := by
    show rotateBlock (endObject F) [(r, false)] [(p, true), (q, true)]
      (flipCup F (r, true) ≫ padLeft F [(r, false)] (stateHom F p q r _)) = φ
    conv_rhs => rw [← rotateBlock_rotateBlock (endObject F) [(p, true), (q, true)] [(r, false)] φ]
    congr 1
    refine Eq.trans ?_ (eq_flipCup_comp_bend (r, true) (w := [(p, true), (q, true)])
      (rotateBlock (endObject F) [(p, true), (q, true)] [(r, false)] φ)).symm
    exact congrArg (flipCup F (r, true) ≫ padLeft F [(r, false)] ·) (stateHom_unitors _)

variable (k) in
/-- States between the objects of the sides as vectors on their word. -/
def triangleStateEquiv {a b c : C} (hp : F p = a) (hr : F r = b) (hq : F q = c) :
    StateSum.triangleSpace a b c ≃ₗ[k]
      (𝟙_ C ⟶ endsObject F [(p, true), (q, true), (r, false)]) :=
  (Linear.homCongr k (eqToIso hr.symm) (eqToIso (by rw [hp, hq]))).trans
    (stateVectorEquiv F p q r k)

/-- Dual states between the objects of the sides as vectors on their word. -/
def triangleDual {a b c : C} (hp : F p = a) (hr : F r = b) (hq : F q = c)
    (y : StateSum.dualTriangleSpace a b c) :
    𝟙_ C ⟶ endsObject F [(r, true), (q, false), (p, false)] :=
  dualVector F p q r (eqToHom (by rw [hp, hq]) ≫ y ≫ eqToHom hr.symm)

/-- A state read at the objects of its sides. -/
theorem triangleStateEquiv_apply (x : F r ⟶ F p ⊗ F q) :
    triangleStateEquiv k (a := F p) (b := F r) (c := F q) rfl rfl rfl x =
        stateVector F p q r x := by
  show stateVector F p q r _ = _
  exact congrArg _ ((Linear.homCongr_apply _ _ _ _).trans
    ((Category.comp_id _).trans (Category.id_comp _)))

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A dual state read at the objects of its sides. -/
theorem triangleDual_apply (y : F p ⊗ F q ⟶ F r) :
    triangleDual (a := F p) (b := F r) (c := F q) rfl rfl rfl y = dualVector F p q r y :=
  congrArg (dualVector F p q r) ((Category.id_comp _).trans (Category.comp_id _))

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A dual state gives equal vectors on sides of equal objects. -/
theorem triangleDual_heq {p' q' r' : κ} {a b c : C} (hp : F p = a) (hr : F r = b) (hq : F q = c)
    (hp' : F p' = a) (hr' : F r' = b) (hq' : F q' = c) (y : StateSum.dualTriangleSpace a b c) :
    HEq (triangleDual hp hr hq y) (triangleDual hp' hr' hq' y) := by
  refine dualVector_heq (hp.trans hp'.symm) (hq.trans hq'.symm) (hr.trans hr'.symm) _ _ ?_
  exact ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).trans
    ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).symm

section Closed

variable [IsSpherical C]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A state and a dual state of three different sides evaluate to the trace of their composite. -/
theorem evaluates_triangle (hn : [p, q, r].Nodup) (x : F r ⟶ F p ⊗ F q) (y : F p ⊗ F q ⟶ F r) :
    Evaluates [stateBlock F p q r x, dualBlock F p q r y] (catTrace (x ≫ y)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hn
  obtain ⟨⟨hpq, hpr⟩, hqr, -⟩ := hn
  refine evaluates_dualBlock (l := [(r, false)]) (rr := []) _ y (by simp [*, eq_comm])
    (by simp [*, eq_comm]) ?_
  convert evaluates_closed (F := F) r (x ≫ y) using 2
  refine ext' rfl (heq_of_eq ?_)
  simp only [Block.apply, stateHom, dualHom, padEnds, padLeft, List.nil_append,
    List.cons_append, tensorList_cons, tensorList_nil, tensorListAppendIso_cons,
    tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [endObject, signedObject]
  monoidal

end Closed

variable [IsFiniteSemisimpleSpherical k C]

/-- The nested pairing of a state with a dual state is their trace pairing. -/
theorem statePairing_triangle (hn : [p, q, r].Nodup) {a b c : C} (hp : F p = a)
    (hr : F r = b) (hq : F q = c) (x : StateSum.triangleSpace a b c)
    (y : StateSum.dualTriangleSpace a b c) :
    TuraevViro.statePairing F k [(p, true), (q, true), (r, false)]
      (triangleStateEquiv k hp hr hq x) (triangleDual hp hr hq y) =
        StateSum.homTracePairing k b (a ⊗ c) x y := by
  subst hp hr hq
  rw [triangleStateEquiv_apply, triangleDual_apply]
  have h₁ := evaluates_statePairing k [(p, true), (q, true), (r, false)] (stateVector F p q r x)
    (dualVector F p q r y)
  have h₂ : Evaluates [(⟨[(r, true), (q, false), (p, false)], dualVector F p q r y⟩ : Block F),
      ⟨_, stateVector F p q r x⟩] (catTrace (x ≫ y)) :=
    .similar (.of_perm (List.Perm.swap ..)) (.similar
      ((Similar.of_isRotation (isRotation_stateVector x).symm _).trans
        ((Similar.of_isRotation (isRotation_dualVector y).symm []).cons _))
      (evaluates_triangle hn x y))
  have hd : (darts [(⟨[(r, true), (q, false), (p, false)], dualVector F p q r y⟩ : Block F),
      ⟨_, stateVector F p q r x⟩]).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hn
    obtain ⟨⟨hpq, hpr⟩, hqr, -⟩ := hn
    simp [darts, *, eq_comm]
  exact (endScalar_eq_iff.2 (Evaluates.unique hd h₂ h₁)).symm

section Tetrahedron

variable {a b c d e f : κ} {A B D E G H : C} (ha : F a = A) (hb : F b = B) (hc : F c = D)
  (hd : F d = E) (he : F e = G) (hf : F f = H) (hn : [a, b, c, d, e, f].Nodup)

include hn

/-- The vectors of the faces of a positive tetrahedron evaluate to its functional. -/
theorem evaluates_triangles_pos (β : H ⟶ E ⊗ B) (δ : B ⟶ D ⊗ A) (α : E ⊗ D ⟶ G)
    (γ : G ⊗ A ⟶ H) :
    Evaluates [(⟨_, triangleStateEquiv k hd hf hb β⟩ : Block F),
      ⟨_, triangleStateEquiv k hc hb ha δ⟩, ⟨_, triangleDual hd he hc α⟩,
      ⟨_, triangleDual he hf ha γ⟩]
      (catTrace (β ≫ E ◁ δ ≫ (α_ E D A).inv ≫ α ▷ A ≫ γ)) := by
  subst ha hb hc hd he hf
  simp only [triangleStateEquiv_apply, triangleDual_apply]
  exact .similar ((((Similar.refl []).cons _ |>.trans
      (Similar.of_isRotation (isRotation_dualVector γ).symm [])).cons _ |>.trans
      (Similar.of_isRotation (isRotation_dualVector α).symm _)).cons _ |>.trans
      (Similar.of_isRotation (isRotation_stateVector δ).symm _) |>.cons _ |>.trans
      (Similar.of_isRotation (isRotation_stateVector β).symm _))
    (evaluates_tetrahedron_pos hn β δ α γ)

/-- The vectors of the faces of a negative tetrahedron evaluate to its functional. -/
theorem evaluates_triangles_neg (α : G ⟶ E ⊗ D) (γ : H ⟶ G ⊗ A) (β : E ⊗ B ⟶ H)
    (δ : D ⊗ A ⟶ B) :
    Evaluates [(⟨_, triangleStateEquiv k he hf ha γ⟩ : Block F),
      ⟨_, triangleStateEquiv k hd he hc α⟩, ⟨_, triangleDual hc hb ha δ⟩,
      ⟨_, triangleDual hd hf hb β⟩]
      (catTrace (γ ≫ α ▷ A ≫ (α_ E D A).hom ≫ E ◁ δ ≫ β)) := by
  subst ha hb hc hd he hf
  simp only [triangleStateEquiv_apply, triangleDual_apply]
  exact .similar ((((Similar.refl []).cons _ |>.trans
      (Similar.of_isRotation (isRotation_dualVector β).symm [])).cons _ |>.trans
      (Similar.of_isRotation (isRotation_dualVector δ).symm _)).cons _ |>.trans
      (Similar.of_isRotation (isRotation_stateVector α).symm _) |>.cons _ |>.trans
      (Similar.of_isRotation (isRotation_stateVector γ).symm _))
    (evaluates_tetrahedron_neg hn α γ β δ)

end Tetrahedron

end Canon.FusionCode

end
