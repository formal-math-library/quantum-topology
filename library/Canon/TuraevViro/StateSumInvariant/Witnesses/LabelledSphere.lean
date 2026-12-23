import Canon.Lemmas.StringNet.SphereLoop
import Canon.Lemmas.StringNet.WordPairing
import Canon.Lemmas.TensorCat.UnitPairing
import Canon.Lemmas.TuraevViro.CellUnit
import Canon.Lemmas.TuraevViro.LoopValues
import Canon.Lemmas.TuraevViro.SmallManifolds
import Canon.TuraevViro.StateSumInvariant

/-!
# The 3-sphere from two balls with any label on its edge

In `TuraevViro.twoBalls` two balls are glued, each bounded by a loop and its two sides.  The dual
graph of the boundary of a ball has one strand between two vertices.  When its label is an object
`A`, the colours of the two sides are the morphisms from the unit object to `A` and to its dual, the
graph evaluates to their pairing, and so the vector of the ball is the canonical element of the two
dual spaces.  The canonical elements of the two balls pair to the dimension of these spaces.

## Main results

* `TuraevViro.LabelledSphere.graphEvaluation_oneLeg`: a strand between two vertices evaluates to the
  pairing of the vertices.
* `TuraevViro.LabelledSphere.cellVector_twoBalls`: the vector of a ball.
* `TuraevViro.LabelledSphere.labelledInvariant_twoBalls`: the vector of the sphere.
-/

universe w v u

namespace TuraevViro.LabelledSphere

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet CombinatorialMapB
open scoped TensorProduct

section Colour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A vertex with one leg. -/
def oneLeg {D : Type*} (P : D → C) {l : List D} {d : D} (h : l = [d]) (z : 𝟙_ C ⟶ P d) :
    𝟙_ C ⟶ listObj P l :=
  z ≫ (castIso P h ≪≫ ρ_ (P d)).inv

/-- Vertices with one leg on equal colours. -/
theorem heq_oneLeg {D D' : Type*} {P : D → C} {P' : D' → C} {l : List D} {d : D} (h : l = [d])
    {l' : List D'} {d' : D'} (h' : l' = [d']) (hP : P d = P' d') {z : 𝟙_ C ⟶ P d}
    {z' : 𝟙_ C ⟶ P' d'} (hz : HEq z z') : HEq (oneLeg P h z) (oneLeg P' h' z') := by
  subst h h'
  simp only [oneLeg, castIso_refl, Iso.refl_trans]
  have key : ∀ (T T' : C), T = T' → ∀ (z : 𝟙_ C ⟶ T) (z' : 𝟙_ C ⟶ T'), HEq z z' →
      HEq (z ≫ (ρ_ T).inv) (z' ≫ (ρ_ T').inv) := by
    rintro T _ rfl z z' hz
    rw [eq_of_heq hz]
  exact key _ _ hP z z' hz

/-- Morphisms on the legs act on the only leg. -/
theorem oneLeg_listMap {D : Type} {P P' : D → C} (G : ∀ d, P d ⟶ P' d) {l : List D} {d : D}
    (h : l = [d]) (z : 𝟙_ C ⟶ P d) : oneLeg P h z ≫ listMap G l = oneLeg P' h (z ≫ G d) := by
  subst h
  simp only [oneLeg, castIso_refl, Iso.refl_trans, listMap_cons, listMap_nil, tensorHom_id,
    Category.assoc, rightUnitor_inv_naturality]
  exact congrArg _ (comp_whiskerRight _ _ _).symm

/-- The nested pairing of two vertices with one leg is the pairing of the legs. -/
theorem oneLeg_pairing {P P' : Unit → C} (p : ∀ x, ExactPairing (P x) (P' x)) (z' : 𝟙_ C ⟶ P' ())
    (z : 𝟙_ C ⟶ P ()) :
    (λ_ (𝟙_ C)).inv ≫ (oneLeg P' (rfl : [()] = [()]) z' ⊗ₘ oneLeg P (rfl : [()] = [()]) z) ≫
        wordEval P P' p [()] = (λ_ (𝟙_ C)).inv ≫ (z' ⊗ₘ z) ≫ (p ()).evaluation := by
  have h1 : ∀ (Q : Unit → C) (z : 𝟙_ C ⟶ Q ()),
      oneLeg Q (rfl : [()] = [()]) z = z ≫ (ρ_ (Q ())).inv := fun Q z => by
    simp only [oneLeg, castIso_refl, Iso.refl_trans]
  rw [wordEval_cons, h1, h1]
  change (λ_ (𝟙_ C)).inv ≫ ((z' ≫ (ρ_ (P' ())).inv) ⊗ₘ (z ≫ (ρ_ (P ())).inv)) ≫
    (𝟙 (P' () ⊗ 𝟙_ C) ≫ (λ_ (P' () ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ (P' ())).hom) ▷ (P () ⊗ 𝟙_ C) ≫
      nestCap (p ()).evaluation (ρ_ (𝟙_ C)).hom = _
  simp only [nestCap, tensorHom_def]
  monoidal

variable [RightRigidCategory C]

/-- Of a vector for an object and one for its dual, the one for a given sign. -/
def pick {A : C} (x : 𝟙_ C ⟶ A) (y : 𝟙_ C ⟶ (Aᘁ : C)) : ∀ s : Bool, 𝟙_ C ⟶ signed s A
  | true => x
  | false => y

/-- Equal signs give equal vectors. -/
theorem heq_pick {A : C} {s s' : Bool} (h : s = s') (x : 𝟙_ C ⟶ A) (y : 𝟙_ C ⟶ (Aᘁ : C)) :
    HEq (pick x y s) (pick x y s') := by
  rw [h]

/-- The vector for the dual, before the vector for the object is slid along the strand. -/
def pickMixed {A : C} (y : 𝟙_ C ⟶ (Aᘁ : C)) : ∀ s : Bool, 𝟙_ C ⟶ mixed s (𝟙_ C) A
  | true => 𝟙 _
  | false => y

/-- Slid to its target, the vector for the object comes back. -/
theorem pickMixed_toTarget {A : C} (x : 𝟙_ C ⟶ A) (y : 𝟙_ C ⟶ (Aᘁ : C)) :
    ∀ s, pickMixed y s ≫ toTarget s x = pick x y s
  | true => Category.id_comp _
  | false => Category.comp_id _

/-- The functional on the dual that a vector gives. -/
def covector {A : C} (x : 𝟙_ C ⟶ A) : (Aᘁ : C) ⟶ unitDual C :=
  @rightAdjointMate C _ _ (𝟙_ C) A (RightRigidCategory.rightDual _) _ x

/-- The value of this functional is the evaluation. -/
theorem comp_covector {A : C} (x : 𝟙_ C ⟶ A) (y : 𝟙_ C ⟶ (Aᘁ : C)) :
    y ≫ covector x ≫ (unitDualIso C).hom = (λ_ (𝟙_ C)).inv ≫ (y ⊗ₘ x) ≫ ε_ A (Aᘁ : C) := by
  have h1 : covector x ▷ 𝟙_ C ≫ ε_ (𝟙_ C) (unitDual C) = (Aᘁ : C) ◁ x ≫ ε_ A (Aᘁ : C) :=
    @rightAdjointMate_comp_evaluation C _ _ (𝟙_ C) A (RightRigidCategory.rightDual _) _ x
  rw [← cancel_epi (ρ_ (𝟙_ C)).hom, ← rightUnitor_naturality, comp_whiskerRight, comp_whiskerRight,
    Category.assoc, Category.assoc, unitDualIso_hom_whiskerRight_comp, h1, tensorHom_def,
    ← unitors_equal, Iso.hom_inv_id_assoc, Category.assoc]

/-- A vertex of the empty graph with one leg. -/
theorem unitWordIso_inv_eq {D : Type} (s : D → Bool) {l : List D} {d : D} (h : l = [d]) :
    (unitWordIso (C := C) s l).inv =
      oneLeg (fun d => signed (s d) (𝟙_ C)) h (signedUnitIso (s d)).inv := by
  subst h
  simp only [oneLeg, castIso_refl, Iso.refl_trans]
  change (λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (s d)).inv ⊗ₘ 𝟙 (𝟙_ C)) = _
  rw [tensorHom_id, unitors_inv_equal, rightUnitor_inv_naturality]

variable [PivotalCategoryB C] {D V E F : Type} [Finite D] (S : CombinatorialMapB D V E F)
  (o : Orientation S) (base : {b : F → D // ∀ f, S.face (b f) = f})

/-- The evaluation of a 2-cell with one side is the evaluation of the label of this side. -/
theorem wordDuality_oneLeg (A : C) (f : F) (hw : walk S (base.1 f) = [base.1 f]) {s : Bool}
    (hs : o.1 (base.1 f) = s) {φ : 𝟙_ C ⟶ boundaryWord S.mirror (mirrorOrientation S o)
      (mirrorBase S base).1 (fun _ => A) f} {ψ : 𝟙_ C ⟶ boundaryWord S o base.1 (fun _ => A) f}
    {z' : 𝟙_ C ⟶ signed (!s) A} {z : 𝟙_ C ⟶ signed s A}
    (hφ : HEq φ (oneLeg (fun _ : Unit => signed (!s) A) (rfl : [()] = [()]) z'))
    (hψ : HEq ψ (oneLeg (fun _ : Unit => signed s A) (rfl : [()] = [()]) z)) :
    (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ (wordDuality S o (fun _ => A) base f).evaluation =
      (λ_ (𝟙_ C)).inv ≫ (z' ⊗ₘ z) ≫ (signedDuality s A).evaluation := by
  subst hs
  have key : ∀ {T T' W : C} (e : T = T') (ε : T' ⊗ W ⟶ 𝟙_ C),
      HEq ((eqToIso e).hom ▷ W ≫ ε) ε := by
    rintro T _ W rfl ε
    simp
  have h1 : HEq (wordDuality S o (fun _ => A) base f).evaluation
      (wordEval (leg S o fun _ => A) (fun d => leg S o (fun _ => A) (S.flip d))
        (legDuality S o fun _ => A) (walk S (base.1 f))) := key (boundaryWord_mirror _ _ _ _ _) _
  have h2 : HEq (wordEval (leg S o fun _ => A) (fun d => leg S o (fun _ => A) (S.flip d))
        (legDuality S o fun _ => A) ([()].map fun _ => base.1 f))
      (wordEval (fun _ : Unit => signed (o.1 (base.1 f)) A) (fun _ => signed (!o.1 (base.1 f)) A)
        (fun _ => signedDuality (o.1 (base.1 f)) A) [()]) :=
    heq_wordEval_congr (fun _ : Unit => base.1 f) _ rfl
      (funext fun _ => congrArg (signed · A) (o.2 _)) (fun _ => key _ _) _
  rw [hw] at h1
  rw [← oneLeg_pairing (P := fun _ : Unit => signed (o.1 (base.1 f)) A)
    (P' := fun _ => signed (!o.1 (base.1 f)) A) (fun _ => signedDuality (o.1 (base.1 f)) A)]
  refine pairing_congr ?_ ?_ (h1.trans h2) hφ hψ
  · exact congrArg (listObj (leg S o fun _ => A)) hw
  · refine (boundaryWord_mirror _ _ _ _ _).trans ?_
    rw [hw]
    exact congrArg (fun T : C => T ⊗ 𝟙_ C) (congrArg (signed · A) (o.2 _))

end Colour

/-- The product of sums of products. -/
theorem sigmaProd_sum {k : Type w} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ p, Finite (κ p)] {V : (Σ p, κ p) → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)] {τ : Type*} [Fintype τ] (u : τ → ∀ i, V i) :
    PiTensorProduct.sigmaProd (fun p => ∑ j, ⨂ₜ[k] f : κ p, u j ⟨p, f⟩) =
      ∑ J : ι → τ, ⨂ₜ[k] i, u (J i.1) i := by
  have := fun p => Fintype.ofFinite (κ p)
  refine PiTensorProduct.ext_of_pairing fun φ => ?_
  rw [PiTensorProduct.sigmaProd, PiTensorProduct.ofPairing_spec]
  change ∏ p, PiTensorProduct.dualDistrib (⨂ₜ[k] f : κ p, φ ⟨p, f⟩)
    (∑ j, ⨂ₜ[k] f : κ p, u j ⟨p, f⟩) = _
  simp only [map_sum, PiTensorProduct.dualDistrib_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun J _ => (Fintype.prod_sigma fun i => φ i (u (J i.1) i)).symm

/-- A walk on the mirror image of the loop on the sphere has one dart. -/
theorem walk_mirror_loopSphere (d : Fin 2) : walk loopSphere.mirror d = [d] := by
  rw [walk_eq_iterate (n := 1) loopSphere.mirror (by norm_num)]
  · rfl
  · revert d; decide
  · intro m hm hm0
    omega

/-- The only side of a 2-cell on the sphere with a loop. -/
theorem loopSphere_base (b : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f}) (f : Fin 2) :
    b.1 f = f := by
  have h : ∀ x : Fin 2, loopSphere.face x = x := by decide
  exact (h _).symm.trans (b.2 f)

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- A graph whose vertices have one leg each, with the same vector `x` or `y` at each of them by its
sign, evaluates to a power of the pairing of the two vectors. -/
theorem graphEvaluation_oneLeg {D V E F : Type} [Finite D] [Fintype F]
    (S : CombinatorialMapB D V E F) (hS : S.HasGenus 0) (o : Orientation S)
    (base : {b : F → D // ∀ f, S.face (b f) = f}) (hw : ∀ f, walk S (base.1 f) = [base.1 f]) {A : C}
    (x : 𝟙_ C ⟶ A) (y : 𝟙_ C ⟶ (Aᘁ : C)) (c : k)
    (hc : (λ_ (𝟙_ C)).inv ≫ (y ⊗ₘ x) ≫ ε_ A (Aᘁ : C) = c • 𝟙 (𝟙_ C)) :
    graphEvaluation k S hS o base (fun _ => A)
        (fun f => oneLeg (leg S o fun _ => A) (hw f) (pick x y (o.1 (base.1 f)))) =
      ∏ f, if o.1 (base.1 f) = true then 1 else c := by
  have hyx : y ≫ covector x = c • (unitDualIso C).inv := by
    rw [← cancel_mono (unitDualIso C).hom, Category.assoc, comp_covector, hc, Linear.smul_comp,
      Iso.inv_hom_id]
  have hb : ∀ s, pickMixed y s ≫ toSource s x =
      (if s = true then 1 else c) • (signedUnitIso (C := C) s).inv := by
    rintro (_ | _)
    · exact hyx
    · exact (Category.id_comp _).trans (one_smul k _).symm
  let ν : ∀ f : F, 𝟙_ C ⟶ listObj (fun d => mixed (o.1 d) (𝟙_ C) A) (walk S (base.1 f)) :=
    fun f => oneLeg (fun d => mixed (o.1 d) (𝟙_ C) A) (hw f) (pickMixed y (o.1 (base.1 f)))
  have hslide := mk_slide (k := k) (M := S) (o := o) (base := base.1) (fun _ => x) ν
  have htgt : (fun f => ν f ≫ listMap (fun d => toTarget (o.1 d) x) (walk S (base.1 f))) =
      fun f => oneLeg (leg S o fun _ => A) (hw f) (pick x y (o.1 (base.1 f))) := by
    funext f
    refine (oneLeg_listMap (P' := leg S o fun _ => A) _ (hw f) _).trans ?_
    exact congrArg _ (pickMixed_toTarget x y _)
  have hsrc : (fun f => ν f ≫ listMap (fun d => toSource (o.1 d) x) (walk S (base.1 f))) =
      fun f => (if o.1 (base.1 f) = true then 1 else c) •
        (unitWordIso (C := C) o.1 (walk S (base.1 f))).inv := by
    funext f
    refine (oneLeg_listMap (P' := leg S o fun _ => 𝟙_ C) _ (hw f) _).trans ?_
    rw [unitWordIso_inv_eq o.1 (hw f), oneLeg, oneLeg, ← Linear.smul_comp]
    exact congrArg (· ≫ _) (hb _)
  rw [htgt, hsrc] at hslide
  have h1 : graphEvaluation k S hS o base (fun _ => A)
      (fun f => oneLeg (leg S o fun _ => A) (hw f) (pick x y (o.1 (base.1 f)))) =
      graphEvaluation k S hS o base (fun _ => 𝟙_ C) fun f =>
        (if o.1 (base.1 f) = true then 1 else c) •
          (unitWordIso (C := C) o.1 (walk S (base.1 f))).inv :=
    congrArg (fun z => sphereEvaluation k S hS o base (toClosed k C S o base.1 z)) hslide.symm
  rw [h1, MultilinearMap.map_smul_univ, graphEvaluation_empty, smul_eq_mul, mul_one]

section Signs

variable (o : twoBalls.EdgeOrientation) (b : twoBalls.FirstSides)

/-- The sign of the only side of a 2-cell. -/
def sideSign (i : Σ p, twoBalls.Face p) : Bool :=
  o.1 ⟨i.1, (b.1 i.1).1 i.2⟩

/-- The two sides of a 2-cell of the 3-sphere have opposite signs. -/
theorem sideSign_partner {i : Σ p, twoBalls.Face p} (h : twoBalls.partner b i ≠ i) :
    sideSign o b (twoBalls.partner b i) = !sideSign o b i := by
  have hstep : ∀ d : Σ p, twoBalls.Dart p, twoBalls.toCellGluing.step.symm d = d := by
    have h1 : ∀ x : Fin 2, (loopSphere.rot⁻¹ * loopSphere.flip) x = x := by decide
    exact fun d => (Equiv.symm_apply_eq _).2 (Sigma.ext rfl (heq_of_eq (h1 d.2).symm))
  change o.1 (twoBalls.firstSide b (twoBalls.partner b i)) = _
  rw [twoBalls.firstSide_partner b h, hstep, o.2.2 _ (twoBalls_isInterior _)]
  rfl

/-- The signs of the two 2-cells of a ball are opposite. -/
theorem sideSign_one (p : Bool) :
    sideSign o b ⟨p, (1 : Fin 2)⟩ = !sideSign o b ⟨p, (0 : Fin 2)⟩ := by
  have h := o.2.1 ⟨p, (0 : Fin 2)⟩
  change o.1 ⟨p, (b.1 p).1 (1 : Fin 2)⟩ = !o.1 ⟨p, (b.1 p).1 (0 : Fin 2)⟩
  rw [loopSphere_base (b.1 p) 1, loopSphere_base (b.1 p) 0]
  exact h

omit [IsAlgClosed k] [CharZero k] in
/-- Of the two 2-cells of a ball one is positive. -/
theorem prod_sideSign (p : Bool) (u v : k) :
    ∏ f : Fin 2, (if sideSign o b ⟨p, f⟩ = true then u else v) = u * v := by
  rw [Fin.prod_univ_two, sideSign_one]
  cases sideSign o b ⟨p, (0 : Fin 2)⟩ <;> simp [mul_comm]

/-- The first ball holds one side of every 2-cell. -/
def firstBall : twoBalls.SideChoice b :=
  ⟨{i | i.1 = true}, fun i hi h => absurd ((congrArg Sigma.fst h).trans hi) (by
      change (!i.1) ≠ true
      rw [hi]
      decide), fun i _ => by
    change i.1 = true ↔ ¬ (!i.1) = true
    cases i.1 <;> decide⟩

end Signs

/-- Vectors for the two signs come from one vector for the object and one for its dual. -/
theorem exists_pick {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {A : C} (s : Fin 2 → Bool) (hs : s 1 = !s 0) (z : ∀ f, 𝟙_ C ⟶ signed (s f) A) :
    ∃ x y, ∀ f, pick x y (s f) = z f := by
  obtain ⟨a, rfl⟩ : ∃ a : Bool, s = ![a, !a] := ⟨s 0, by
    funext f; fin_cases f <;> simp [hs]⟩
  cases a
  · refine ⟨z 1, z 0, fun f => ?_⟩
    fin_cases f <;> rfl
  · refine ⟨z 0, z 1, fun f => ?_⟩
    fin_cases f <;> rfl

variable (o : twoBalls.EdgeOrientation) (b : twoBalls.FirstSides) {A : C}

/-- The colours of the 2-cells given by a vector for the label and one for its dual. -/
noncomputable def colour (x : 𝟙_ C ⟶ A) (y : 𝟙_ C ⟶ (Aᘁ : C)) (i : Σ p, twoBalls.Face p) :
    twoBalls.faceColours o b (fun _ => A) i :=
  oneLeg (leg loopSphere (o.onCell i.1) fun _ => A) (walk_loopSphere _)
    (pick x y (sideSign o b i))

variable (e : (𝟙_ C ⟶ (Aᘁ : C)) ≃ₗ[k] Module.Dual k (𝟙_ C ⟶ A))
  (he : ∀ (φ : 𝟙_ C ⟶ (Aᘁ : C)) (ψ : 𝟙_ C ⟶ A),
    (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ ε_ A (Aᘁ : C) = e φ ψ • 𝟙 (𝟙_ C))

include he in
omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- The pairing of vectors with opposite signs. -/
theorem pick_pairing (x x' : 𝟙_ C ⟶ A) (y y' : 𝟙_ C ⟶ (Aᘁ : C)) : ∀ s : Bool,
    (λ_ (𝟙_ C)).inv ≫ (pick x y (!s) ⊗ₘ pick x' y' s) ≫ (signedDuality s A).evaluation =
      (if s = true then e y x' else e y' x) • 𝟙 (𝟙_ C)
  | true => he y x'
  | false => ((isMatchedPair_signedDuality false A).pairing_eq
      (IsFusion.unit_end (k := k) (C := C)) x y').trans (he y' x)

include he in
omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- The pairing of colours of a 2-cell from outside and from inside. -/
theorem coFaceColours_colour (p : Bool) (f : Fin 2) (x x' : 𝟙_ C ⟶ A) (y y' : 𝟙_ C ⟶ (Aᘁ : C))
    {φ : 𝟙_ C ⟶ boundaryWord (twoBalls.sphere p).mirror
      (mirrorOrientation (twoBalls.sphere p) (o.onCell p))
      (mirrorBase (twoBalls.sphere p) (b.1 p)).1 (twoBalls.cellLabel (fun _ => A) p) f}
    (hφ : HEq φ (oneLeg (fun _ : Unit => signed (!sideSign o b ⟨p, f⟩) A) (rfl : [()] = [()])
      (pick x y (!sideSign o b ⟨p, f⟩)))) :
    twoBalls.coFaceColours k o b (fun _ => A) p f φ (colour o b x' y' ⟨p, f⟩) =
      if sideSign o b ⟨p, f⟩ = true then e y x' else e y' x := by
  refine smul_id_injective k (id_ne_zero_of_bijective_algebraMap
    (IsFusion.unit_end (k := k) (C := C))) ?_
  refine Eq.trans (faceDuality_spec (twoBalls.sphere p) (o.onCell p) k
    (twoBalls.cellLabel (fun _ => A) p) (b.1 p) f φ (colour o b x' y' ⟨p, f⟩)).symm ?_
  have hψ : HEq (colour o b x' y' ⟨p, f⟩)
      (oneLeg (fun _ : Unit => signed (sideSign o b ⟨p, f⟩) A) (rfl : [()] = [()])
        (pick x' y' (sideSign o b ⟨p, f⟩))) :=
    heq_oneLeg (P := leg loopSphere (o.onCell p) fun _ => A) (walk_loopSphere _) rfl rfl HEq.rfl
  refine (wordDuality_oneLeg loopSphere (o.onCell p) (b.1 p) A f (walk_loopSphere _)
    (s := sideSign o b ⟨p, f⟩) rfl hφ hψ).trans ?_
  exact pick_pairing k e he x x' y y' _

include he in
omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- The evaluation of a 2-cell of the 3-sphere on colours of its two sides. -/
theorem sidePairing_colour {i : Σ p, twoBalls.Face p} (h : twoBalls.partner b i ≠ i)
    (x x' : 𝟙_ C ⟶ A) (y y' : 𝟙_ C ⟶ (Aᘁ : C)) :
    twoBalls.sidePairing o b (fun _ => A) k i h (colour o b x' y' i)
        (colour o b x y (twoBalls.partner b i)) =
      if sideSign o b i = true then e y x' else e y' x := by
  refine smul_id_injective k (id_ne_zero_of_bijective_algebraMap
    (IsFusion.unit_end (k := k) (C := C))) ?_
  refine Eq.trans (twoBalls.sidePairing_spec o b (fun _ => A) k i h _ _).symm ?_
  have hψ : HEq (colour o b x' y' i)
      (oneLeg (fun _ : Unit => signed (sideSign o b i) A) (rfl : [()] = [()])
        (pick x' y' (sideSign o b i))) :=
    heq_oneLeg (P := leg loopSphere (o.onCell i.1) fun _ => A) (walk_loopSphere _) rfl rfl HEq.rfl
  have hcast : ∀ {T T' : C} (e : T = T') (f : 𝟙_ C ⟶ T), HEq (f ≫ eqToHom e) f := by
    rintro T _ rfl f
    simp
  have hs := sideSign_partner o b h
  have hφ : HEq (colour o b x y (twoBalls.partner b i) ≫
        eqToHom (twoBalls.partnerWord_eq o b (fun _ => A) h))
      (oneLeg (fun _ : Unit => signed (!sideSign o b i) A) (rfl : [()] = [()])
        (pick x y (!sideSign o b i))) :=
    (hcast _ _).trans (heq_oneLeg (P := leg loopSphere (o.onCell (twoBalls.partner b i).1) fun _ => A)
      (walk_loopSphere _) rfl (congrArg (signed · A) hs) (heq_pick hs x y))
  refine (wordDuality_oneLeg loopSphere (o.onCell i.1) (b.1 i.1) A i.2 (walk_loopSphere _)
    (s := sideSign o b i) rfl hφ hψ).trans ?_
  exact pick_pairing k e he x x' y y' _

include he in
/-- **The vector of a ball** is the canonical element of the dual spaces of colours of its two
2-cells: the sum over a basis and its dual basis. -/
theorem cellVector_twoBalls {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι k (𝟙_ C ⟶ A)) (p : Bool) :
    twoBalls.cellVector k o b (fun _ => A) p =
      ∑ j, ⨂ₜ[k] f : Fin 2, colour o b (B j) (e.symm (B.coord j)) ⟨p, f⟩ := by
  have := fun f : twoBalls.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (twoBalls.sphere p) (o.onCell p) (b.1 p).1 (twoBalls.cellLabel (fun _ => A) p) f)
  refine PiTensorProduct.ext_of_pairing fun ξ => ?_
  obtain ⟨φ, rfl⟩ : ∃ φ, ξ = fun f => twoBalls.coFaceColours k o b (fun _ => A) p f (φ f) :=
    ⟨fun f => (twoBalls.coFaceColours k o b (fun _ => A) p f).symm (ξ f), by simp⟩
  refine (twoBalls.cellVector_pairing k o b (fun _ => A) p φ).trans ?_
  have hrot : ∀ d : Fin 2, loopSphere.rot d = loopSphere.flip d := by decide
  let o' := mirrorOrientation (twoBalls.sphere p) (o.onCell p)
  let b' := mirrorBase (twoBalls.sphere p) (b.1 p)
  have hsign : ∀ f : Fin 2, o'.1 (b'.1 f) = !sideSign o b ⟨p, f⟩ := fun f => by
    change o.1 ⟨p, loopSphere.rot ((b.1 p).1 f)⟩ = _
    rw [hrot]
    exact o.2.1 ⟨p, (b.1 p).1 f⟩
  obtain ⟨x, y, hxy⟩ := exists_pick (fun f => o'.1 (b'.1 f))
    (by simp only [hsign]; rw [sideSign_one])
    fun f => φ f ≫ (castIso (leg (twoBalls.sphere p).mirror o' fun _ => A)
      (walk_mirror_loopSphere (b'.1 f)) ≪≫ ρ_ _).hom
  have hφ : φ = fun f => oneLeg (leg (twoBalls.sphere p).mirror o' fun _ => A)
      (walk_mirror_loopSphere (b'.1 f)) (pick x y (o'.1 (b'.1 f))) := by
    funext f
    rw [hxy]
    exact (((Category.assoc _ _ _).trans (congrArg (φ f ≫ ·) (Iso.hom_inv_id _))).trans
      (Category.comp_id _)).symm
  have hev : graphEvaluation k (twoBalls.sphere p).mirror (twoBalls.hasGenus_sphere p).mirror o' b'
      (twoBalls.cellLabel (fun _ => A) p) φ = e y x := by
    rw [hφ]
    refine (graphEvaluation_oneLeg k (twoBalls.sphere p).mirror (twoBalls.hasGenus_sphere p).mirror
      o' b' (fun f => walk_mirror_loopSphere (b'.1 f)) x y (e y x) (he y x)).trans ?_
    refine Eq.trans (Finset.prod_congr rfl fun f _ => ?_)
      ((prod_sideSign k o b p (e y x) 1).trans (mul_one _))
    rw [hsign]
    cases sideSign o b ⟨p, f⟩ <;> rfl
  rw [hev]
  have hpair : ∀ (x' : 𝟙_ C ⟶ A) (y' : 𝟙_ C ⟶ (Aᘁ : C)) (f : Fin 2),
      twoBalls.coFaceColours k o b (fun _ => A) p f (φ f) (colour o b x' y' ⟨p, f⟩) =
        if sideSign o b ⟨p, f⟩ = true then e y x' else e y' x := fun x' y' f =>
    coFaceColours_colour k o b e he p f x x' y y' (by
      rw [hφ]
      exact heq_oneLeg (P := leg (twoBalls.sphere p).mirror o' fun _ => A)
        (P' := fun _ : Unit => signed (!sideSign o b ⟨p, f⟩) A) (walk_mirror_loopSphere _) rfl
        (congrArg (signed · A) (hsign f)) (heq_pick (hsign f) x y))
  rw [map_sum]
  simp only [PiTensorProduct.dualDistrib_apply, hpair, LinearEquiv.apply_symm_apply]
  refine Eq.trans ?_
    (Finset.sum_congr rfl fun j _ => prod_sideSign k o b p (e y (B j)) (B.coord j x)).symm
  conv_lhs => rw [← B.sum_repr x, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul, smul_eq_mul, mul_comm, Module.Basis.coord_apply]

include he in
omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- The contraction of colours of the two balls. -/
theorem contractInterior_colour (x : Bool → (𝟙_ C ⟶ A)) (y : Bool → (𝟙_ C ⟶ (Aᘁ : C))) :
    twoBalls.contractInterior b k o (fun _ => A) (⨂ₜ[k] i, colour o b (x i.1) (y i.1) i) =
      (e (y false) (x true) * e (y true) (x false)) •
        ⨂ₜ[k] t : twoBalls.BoundaryFace, isEmptyElim t := by
  refine (twoBalls.contractInterior_tprod b k o (fun _ => A) (firstBall b) _).trans ?_
  refine congrArg₂ _ ?_ (congrArg _ (funext isEmptyElim))
  let g : Fin 2 → (firstBall b).chosen := fun f => ⟨⟨true, f⟩, rfl⟩
  have hg : Function.Bijective g := by
    refine ⟨fun f f' h => ?_, fun ⟨⟨p, f⟩, hp⟩ => ⟨f, ?_⟩⟩
    · exact eq_of_heq (Sigma.mk.inj (Subtype.mk.inj h)).2
    · obtain rfl : p = true := hp
      rfl
  rw [← finprod_eq_of_bijective g hg fun f => rfl, finprod_eq_prod_of_fintype]
  refine Eq.trans (Finset.prod_congr rfl fun f _ => ?_)
    (prod_sideSign k o b true (e (y false) (x true)) (e (y true) (x false)))
  exact sidePairing_colour k o b e he _ (x false) (x true) (y false) (y true)

/-- **The 3-sphere from two balls with the label `A` on its edge**: the vectors of the two balls pair
to the number of linearly independent morphisms from the unit object to `A`. -/
theorem labelledInvariant_twoBalls (A : C) :
    twoBalls.labelledInvariant k o b (fun _ => A) =
      (Module.finrank k (𝟙_ C ⟶ A) : k) • ⨂ₜ[k] t : twoBalls.BoundaryFace, isEmptyElim t := by
  classical
  have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) A
  obtain ⟨e, he⟩ := exists_linearEquiv_dual_unit_hom (k := k) A (Aᘁ : C)
  let B := Module.finBasis k (𝟙_ C ⟶ A)
  let u : Fin (Module.finrank k (𝟙_ C ⟶ A)) → ∀ i, twoBalls.faceColours o b (fun _ => A) i :=
    fun j i => colour o b (B j) (e.symm (B.coord j)) i
  let _ := Fintype.ofFinite twoBalls.Cell
  have := fun i : Σ p, twoBalls.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (twoBalls.sphere i.1) (o.onCell i.1) (b.1 i.1).1
      (twoBalls.cellLabel (fun _ => A) i.1) i.2)
  have hv : PiTensorProduct.sigmaProd (V := fun i => twoBalls.faceColours o b (fun _ => A) i)
      (fun p => twoBalls.cellVector k o b (fun _ => A) p) =
      ∑ J : twoBalls.Cell → Fin (Module.finrank k (𝟙_ C ⟶ A)), ⨂ₜ[k] i, u (J i.1) i :=
    (congrArg _ (funext fun p => cellVector_twoBalls k o b e he B p)).trans (sigmaProd_sum u)
  refine (congrArg (twoBalls.contractInterior b k o fun _ => A) hv).trans ?_
  rw [map_sum]
  refine (Finset.sum_congr rfl fun J _ => contractInterior_colour k o b e he (fun p => B (J p))
    fun p => e.symm (B.coord (J p))).trans ?_
  rw [← Finset.sum_smul]
  refine congrArg (· • _) ?_
  have hδ : ∀ i j, e (e.symm (B.coord i)) (B j) = if i = j then (1 : k) else 0 := fun i j => by
    rw [LinearEquiv.apply_symm_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    simp only [eq_comm]
  simp only [hδ]
  refine (Fintype.sum_equiv (Equiv.boolArrowEquivProd _) _
    (fun q : Fin (Module.finrank k (𝟙_ C ⟶ A)) × Fin (Module.finrank k (𝟙_ C ⟶ A)) =>
      if q.1 = q.2 then (1 : k) else 0) fun J => ?_).trans ?_
  · change _ = if J false = J true then (1 : k) else 0
    by_cases h : J false = J true <;> simp [h, eq_comm]
  · rw [Fintype.sum_prod_type]
    simp

end TuraevViro.LabelledSphere
