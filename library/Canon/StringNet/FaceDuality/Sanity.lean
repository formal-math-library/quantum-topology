import Canon.Lemmas.CombinatorialMap.MoveMaps
import Canon.Lemmas.StringNet.FaceDualityTurn
import Canon.Lemmas.StringNet.LabelNatural
import Canon.Lemmas.StringNet.LabelSlide
import Canon.Lemmas.StringNet.PairingCompose
import Canon.Lemmas.StringNet.FaceDualityUnit
import Canon.Lemmas.StringNet.TwoSidedPairing
import Canon.StringNet.FaceDuality

/-!
# Tests for the duality of the two orientations of a face

* The value is the scalar of the nested evaluations.
* On a 2-cell with two sides labelled by `A` and its dual, the coevaluations of the two
  orientations pair to the trace of the identity of `A`, its dimension, through the evaluation of
  the pivotal structure; a bigon on the sphere is such a 2-cell.
* The colours of the empty graph pair to one, so the normalisation is that of the evaluations.
* The order of the two colours does not matter: seen from the other orientation, `ψ` and `φ` pair as `φ` and `ψ` do.
* The pairing is non-degenerate on both sides, and isomorphisms of the labels keep it.
* Morphisms of the labels that need not be invertible may act from either side.
* When both colours are turned to another first side of the face, the scalar stays, so the
  duality is compatible with the cyclic rotations of the words.
* The pairing of vertices composed along a simple strand is, up to the dimension of the strand,
  the product of their pairings.
* No other linear equivalence has the scalars of the evaluation.
-/

namespace StringNet.FaceDualitySanity

universe w v u

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (f : F)

/-- The value is the scalar of the nested evaluations. -/
theorem value (X : E → C)
    (φ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ (wordDuality M o X base f).evaluation =
      faceDuality M o k X base f φ ψ • 𝟙 (𝟙_ C) :=
  faceDuality_spec M o k X base f φ ψ

/-- The colours of the empty graph pair to one. -/
theorem unit_colours :
    faceDuality M o k (fun _ => 𝟙_ C) base f
      (unitWordIso (mirrorOrientation M o).1 (walk M.mirror ((mirrorBase M base).1 f))).inv
      (unitWordIso o.1 (walk M (base.1 f))).inv = 1 :=
  faceDuality_unit k M o base f

/-- A colour that pairs to zero with all colours of the other orientation is zero. -/
theorem nondegenerate_right (X : E → C) (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f)
    (h : ∀ φ, faceDuality M o k X base f φ ψ = 0) : ψ = 0 := by
  have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) (boundaryWord M o base.1 X f)
  refine (Module.forall_dual_apply_eq_zero_iff k ψ).1 fun χ => ?_
  obtain ⟨φ, rfl⟩ := (faceDuality M o k X base f).surjective χ
  exact h φ

/-- A colour of the other orientation that pairs to zero with all colours is zero. -/
theorem nondegenerate_left (X : E → C)
    (φ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)
    (h : ∀ ψ, faceDuality M o k X base f φ ψ = 0) : φ = 0 :=
  (faceDuality M o k X base f).injective ((LinearMap.ext h).trans (map_zero _).symm)

/-- Isomorphisms of the labels keep the pairing. -/
theorem natural {X Y : E → C} (e : ∀ i, X i ≅ Y i)
    (χ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    faceDuality M o k Y base f
        (χ ≫ wordMap M.mirror (mirrorOrientation M o) (mirrorBase M base).1 e f)
        (ψ ≫ wordMap M o base.1 e f) =
      faceDuality M o k X base f χ ψ :=
  faceDuality_wordMap M o k base e f χ ψ

/-- On a face with two sides labelled by `A` and its dual, the coevaluations of the two
orientations pair to the right trace of the identity of `A`. -/
theorem two_sided (hw : (walk M (base.1 f)).map o.1 = [true, false]) (A : C)
    (h : A ⊗ (Aᘁ : C) ⊗ 𝟙_ C = boundaryWord M o base.1 (fun _ => A) f)
    (h' : A ⊗ (Aᘁ : C) ⊗ 𝟙_ C =
      boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 (fun _ => A) f) :
    faceDuality M o k (fun _ => A) base f
        ((η_ A (Aᘁ : C) ≫ A ◁ (ρ_ (Aᘁ : C)).inv) ≫ eqToHom h')
        ((η_ A (Aᘁ : C) ≫ A ◁ (ρ_ (Aᘁ : C)).inv) ≫ eqToHom h) • 𝟙 (𝟙_ C) =
      PivotalCategoryB.rightTrace (𝟙 A) := by
  rw [← faceDuality_spec, ← twoSided_pairing A]
  have key : ∀ {T T' B : C} (e : T = T') (ε : T' ⊗ B ⟶ 𝟙_ C),
      HEq ((eqToIso e).hom ▷ B ≫ ε) ε := by
    rintro T T' B rfl ε
    simp
  have hsd : ∀ {b : Bool} {T : C} (e : T = signed (!b) A),
      HEq ((eqToIso e).hom ▷ signed b A ≫ (signedDuality b A).evaluation)
        (signedDuality b A).evaluation := by
    rintro b T rfl
    simp
  have hg : (fun d => leg M o (fun _ => A) (M.flip d)) = fun d => signed (!o.1 d) A :=
    funext fun d => congrArg (fun b => signed b A) (o.2 d)
  have he : HEq (wordDuality M o (fun _ => A) base f).evaluation
      (wordEval (fun b => signed b A) (fun b => signed (!b) A) (fun b => signedDuality b A)
        [true, false]) := by
    refine (key (boundaryWord_mirror _ _ _ _ _) _).trans ?_
    have h₁ := heq_wordEval_congr id (legDuality M o fun _ => A) rfl hg
      (p := fun d => signedDuality (o.1 d) A) (fun d => hsd _) (walk M (base.1 f))
    rw [List.map_id] at h₁
    have h₂ := heq_wordEval_map o.1 (h := fun b => signed b A) (h' := fun b => signed (!b) A)
      (fun b => signedDuality b A) (fun d => signedDuality (o.1 d) A) (fun _ => rfl)
      (walk M (base.1 f))
    rw [hw] at h₂
    exact h₁.trans h₂.symm
  exact pairing_congr h.symm h'.symm he (comp_eqToHom_heq _ _) (comp_eqToHom_heq _ _)

omit [Field k] [Preadditive C] [IsFusion k C] [PivotalCategoryB C] in
/-- A bigon on the sphere, with one of its edges along it and one against it, has such words. -/
theorem two_sided_bigon (A : C) : ∃ (o : Orientation CombinatorialMapB.bigonSphere)
    (base : {b : Fin 2 → Fin 4 // ∀ f, CombinatorialMapB.bigonSphere.face (b f) = f}),
    (walk CombinatorialMapB.bigonSphere (base.1 0)).map o.1 = [true, false] ∧
    A ⊗ (Aᘁ : C) ⊗ 𝟙_ C = boundaryWord CombinatorialMapB.bigonSphere o base.1 (fun _ => A) 0 ∧
    A ⊗ (Aᘁ : C) ⊗ 𝟙_ C = boundaryWord CombinatorialMapB.bigonSphere.mirror
      (mirrorOrientation _ o) (mirrorBase _ base).1 (fun _ => A) 0 := by
  let M := CombinatorialMapB.bigonSphere
  let o : Orientation M := ⟨![true, true, false, false], by decide⟩
  let base : {b : Fin 2 → Fin 4 // ∀ f, M.face (b f) = f} := ⟨![0, 1], by decide⟩
  have hp : Function.minimalPeriod (M.rot⁻¹ * M.flip) (0 : Fin 4) = 2 :=
    Function.minimalPeriod_eq_prime (p := 2) (by decide) (by decide)
  have hw : walk M (base.1 0) = [0, 3] := by
    change List.iterate (M.rot⁻¹ * M.flip) (0 : Fin 4) (Function.minimalPeriod _ (0 : Fin 4)) = _
    rw [hp]
    decide
  refine ⟨o, base, ?_, ?_, ?_⟩
  · rw [hw]
    rfl
  · change _ = listObj (leg M o fun _ => A) (walk M (base.1 0))
    rw [hw]
    rfl
  · rw [boundaryWord_mirror, hw]
    rfl

/-- On a bigon of the sphere with labels `A` and its dual there are colours of the two orientations
that pair to the right trace of the identity of `A`. -/
theorem two_sided_bigon_value (A : C) :
    ∃ (o : Orientation CombinatorialMapB.bigonSphere)
      (base : {b : Fin 2 → Fin 4 // ∀ f, CombinatorialMapB.bigonSphere.face (b f) = f})
      (φ : 𝟙_ C ⟶ boundaryWord CombinatorialMapB.bigonSphere.mirror (mirrorOrientation _ o)
        (mirrorBase _ base).1 (fun _ => A) 0)
      (ψ : 𝟙_ C ⟶ boundaryWord CombinatorialMapB.bigonSphere o base.1 (fun _ => A) 0),
      faceDuality CombinatorialMapB.bigonSphere o k (fun _ => A) base 0 φ ψ • 𝟙 (𝟙_ C) =
        PivotalCategoryB.rightTrace (𝟙 A) := by
  obtain ⟨o, base, hw, h, h'⟩ := two_sided_bigon A
  exact ⟨o, base, _, _, two_sided k _ o base 0 hw A h h'⟩

omit [Field k] [Preadditive C] [IsFusion k C] [PivotalCategoryB C] in
/-- The mirror image of the mirror image of a face has the word of the face. -/
theorem word_mirror_mirror (X : E → C) :
    boundaryWord M o base.1 X f = boundaryWord M.mirror.mirror
      (mirrorOrientation M.mirror (mirrorOrientation M o))
      (mirrorBase M.mirror (mirrorBase M base)).1 X f := by
  rw [boundaryWord_mirror]
  change listObj (leg M o X) (walk M (base.1 f)) =
    listObj (fun d => leg M o X (M.flip d)) (walk M.mirror (M.rot (base.1 f))).reverse
  rw [walk_mirror_rot M (M' := M.mirror) rfl rfl, ← List.map_reverse, List.reverse_reverse,
    listObj_map]
  simp only [M.flip_flip]

/-- The order of the two colours does not matter: the pairing of the opposite orientation gives
the same scalar to the same two colours, exchanged. -/
theorem other_order [MonoidalPreadditive C] [MonoidalLinear k C] (X : E → C)
    (φ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    faceDuality M.mirror (mirrorOrientation M o) k X (mirrorBase M base) f
        (ψ ≫ eqToHom (word_mirror_mirror M o base f X)) φ =
      faceDuality M o k X base f φ ψ := by
  have hunit := IsFusion.unit_end (k := k) (C := C)
  refine smul_id_injective k (id_ne_zero_of_bijective_algebraMap hunit) ?_
  change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
  rw [← faceDuality_spec, ← faceDuality_spec]
  let l := walk M (base.1 f)
  let s := o.1
  let Z : D → C := fun d => X (M.edge d)
  have key : ∀ {T T' B : C} (e : T = T') (ε : T' ⊗ B ⟶ 𝟙_ C),
      HEq ((eqToIso e).hom ▷ B ≫ ε) ε := by
    rintro T T' B rfl ε
    simp
  have hsd : ∀ {b : Bool} {Z₁ : C} {T : C} (e : T = signed (!b) Z₁),
      HEq ((eqToIso e).hom ▷ signed b Z₁ ≫ (signedDuality b Z₁).evaluation)
        (signedDuality b Z₁).evaluation := by
    rintro b Z₁ T rfl
    simp
  have hg : ∀ d, leg M o X (M.flip d) = signed (!s d) (Z d) := fun d =>
    congrArg₂ signed (o.2 d) (congrArg X (M.edge_flip_eq d))
  have h₁ : HEq (wordDuality M o X base f).evaluation
      (wordEval (fun d => signed (s d) (Z d)) (fun d => signed (!s d) (Z d))
        (fun d => signedDuality (s d) (Z d)) l) := by
    refine (key (boundaryWord_mirror _ _ _ _ _) _).trans ?_
    have h := heq_wordEval_congr id (legDuality M o X) rfl (funext hg)
      (p := fun d => signedDuality (s d) (Z d)) (fun d => hsd _) l
    rwa [List.map_id] at h
  have hl : walk M.mirror (M.rot (base.1 f)) = l.reverse.map M.flip :=
    walk_mirror_rot M (M' := M.mirror) rfl rfl _
  have hback : ∀ d, HEq (signedDuality (s (M.flip d)) (Z (M.flip d))).evaluation
      (signedDualityBack (s d) (Z d)).evaluation := fun d => by
    change HEq (signedDuality (o.1 (M.flip d)) (X (M.edge (M.flip d)))).evaluation _
    rw [o.2 d, M.edge_flip_eq]
    change HEq (signedDuality (!o.1 d) _).evaluation
      (signedDualityBack (o.1 d) (X (M.edge d))).evaluation
    cases o.1 d <;> rfl
  have h₂ : HEq (wordDuality M.mirror (mirrorOrientation M o) X (mirrorBase M base) f).evaluation
      (wordEval (fun d => signed (!s d) (Z d)) (fun d => signed (s d) (Z d))
        (fun d => signedDualityBack (s d) (Z d)) l.reverse) := by
    refine (key (boundaryWord_mirror _ _ _ _ _) _).trans ?_
    change HEq (wordEval _ _ (legDuality M.mirror (mirrorOrientation M o) X)
      (walk M.mirror (M.rot (base.1 f)))) _
    rw [hl]
    refine heq_wordEval_congr M.flip (legDuality M.mirror (mirrorOrientation M o) X) (funext hg)
      (funext fun d => ?_) (fun d => (hsd _).trans (hback d)) l.reverse
    change leg M o X (M.flip (M.flip d)) = _
    rw [M.flip_flip]
  have hA : boundaryWord M o base.1 X f = listObj (fun d => signed (s d) (Z d)) l := rfl
  have hB : boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f =
      listObj (fun d => signed (!s d) (Z d)) l.reverse := by
    rw [boundaryWord_mirror]
    exact congrArg (fun g => listObj g l.reverse) (funext hg)
  have hA' : boundaryWord M.mirror.mirror (mirrorOrientation M.mirror (mirrorOrientation M o))
      (mirrorBase M.mirror (mirrorBase M base)).1 X f =
      listObj (fun d => signed (s d) (Z d)) l.reverse.reverse := by
    rw [← word_mirror_mirror, List.reverse_reverse]
  rw [pairing_congr hB hA' h₂ (φ' := (ψ ≫ eqToHom (word_mirror_mirror M o base f X)) ≫ eqToHom hA')
      (comp_eqToHom_heq _ _).symm (ψ' := φ ≫ eqToHom hB) (comp_eqToHom_heq _ _).symm,
    pairing_congr hA hB h₁ (φ' := φ ≫ eqToHom hB) (comp_eqToHom_heq _ _).symm
      (ψ' := ψ ≫ eqToHom hA) (comp_eqToHom_heq _ _).symm]
  exact (signed_pairing_symm hunit s Z l (φ ≫ eqToHom hB) (ψ ≫ eqToHom hA) _
    (((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _)).trans
      (comp_eqToHom_heq _ _).symm)).symm

/-- Morphisms of the labels, invertible or not, may act on the colours from either side. -/
theorem slide {X Y : E → C} (g : ∀ e, X e ⟶ Y e)
    (χ : 𝟙_ C ⟶ listObj (fun d => mixed ((mirrorOrientation M o).1 d) (X (M.mirror.edge d))
      (Y (M.mirror.edge d))) (walk M.mirror ((mirrorBase M base).1 f)))
    (ψ : 𝟙_ C ⟶ listObj (fun d => mixed (o.1 d) (X (M.edge d)) (Y (M.edge d)))
      (walk M (base.1 f))) :
    faceDuality M o k Y base f
        (χ ≫ listMap (fun d => toTarget ((mirrorOrientation M o).1 d) (g (M.mirror.edge d))) _)
        (ψ ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _) =
      faceDuality M o k X base f
        (χ ≫ listMap (fun d => toSource ((mirrorOrientation M o).1 d) (g (M.mirror.edge d))) _)
        (ψ ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _) :=
  faceDuality_slide M o base k g f χ ψ

/-- Turning both colours to another first side of the face keeps their pairing. -/
theorem turn [IsSpherical C] (base' : {b : F → D // ∀ f, M.face (b f) = f}) (X : E → C)
    (χ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    faceDuality M o k X base' f
        (turnWalk M.mirror (leg M.mirror (mirrorOrientation M o) X)
          (((mirrorBase M base).2 f).trans ((mirrorBase M base').2 f).symm) χ)
        (turnWalk M (leg M o X) ((base.2 f).trans (base'.2 f).symm) ψ) =
      faceDuality M o k X base f χ ψ :=
  faceDuality_turnWalk M o k X base base' f χ ψ

omit [IsFusion k C] in
/-- Nested evaluations of vertices composed along a simple strand give the product of the
evaluations of the factors, divided by the dimension of the strand. -/
theorem composed [MonoidalPreadditive C] [MonoidalLinear k C] {A A' B B' Z : C}
    [ExactPairing A A'] [ExactPairing B B'] (hZ : ∀ u : Z ⟶ Z, ∃ s : k, s • 𝟙 Z = u)
    (φ : 𝟙_ C ⟶ A ⊗ Z) (φ' : 𝟙_ C ⟶ (Zᘁ : C) ⊗ A') (ψ : 𝟙_ C ⟶ (Zᘁ : C) ⊗ B)
    (ψ' : 𝟙_ C ⟶ B' ⊗ Z) :
    PivotalCategoryB.dim Z ≫ (λ_ (𝟙_ C)).inv ≫
        (composeAlong ψ' φ' ⊗ₘ composeAlong φ ψ) ≫ nestCap (ε_ A A') (ε_ B B') =
      ((λ_ (𝟙_ C)).inv ≫ (φ' ⊗ₘ φ) ≫ nestCap (ε_ A A') (ε_ Z (Zᘁ : C))) ≫
        ((λ_ (𝟙_ C)).inv ≫ (ψ' ⊗ₘ ψ) ≫
          nestCap (pivotalEvaluation Z) (ε_ B B')) :=
  dim_comp_nestCap_compose hZ φ φ' ψ ψ'

/-- No choice is left in the duality: the scalars of the evaluation determine it. -/
theorem unique (X : E → C)
    (e : (𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f) ≃ₗ[k]
      Module.Dual k (𝟙_ C ⟶ boundaryWord M o base.1 X f))
    (he : ∀ φ ψ, (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ (wordDuality M o X base f).evaluation =
      e φ ψ • 𝟙 (𝟙_ C)) : e = faceDuality M o k X base f :=
  eq_faceDuality M o base k X f e he

end StringNet.FaceDualitySanity
