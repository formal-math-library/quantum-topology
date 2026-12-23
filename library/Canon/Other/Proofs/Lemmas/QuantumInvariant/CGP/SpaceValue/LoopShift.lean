import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.WeightShiftRibbon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationMapColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RenormalizedInvariant

/-!
# Evaluations under shifts of the colours

When every colour of a sliced diagram is replaced by one whose weights are shifted, the morphism
of the diagram changes by a power of `q` for each crossing, linear in the degrees of the colours,
and by a sign for each extremum that runs to the right.

## Main definitions

* `Canon.UnrolledWeightModule.endShift`, `Canon.UnrolledWeightModule.endsShift`
* `Canon.UnrolledWeightModule.shiftPhase`

## Main results

* `Canon.UnrolledWeightModule.intertwines_evalPath`: the morphism of a diagram under shifts.
* `Canon.UnrolledWeightModule.isLevelValue_mapColours_of_shift`: the value of a closed diagram.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup SlicedTangle WeightShift RenormalizedInvariant

universe u v

variable {r : ℕ} [r.AtLeastTwo] {κ : Type u} (k : κ → ℤ) (g : κ → ℂ)

/-- The shift at an end. -/
def endWinding : TangleEnd κ → ℤ
  | (c, true) => k c
  | (c, false) => -k c

/-- The total shift on a line of ends. -/
def endsWinding : List (TangleEnd κ) → ℤ
  | [] => 0
  | a :: s => endWinding k a + endsWinding s

/-- The degree at an end, when the colours have the degrees `g`. -/
def endDegree : TangleEnd κ → ℂ
  | (c, true) => g c
  | (c, false) => -g c

@[simp] lemma endsWinding_append (s s' : List (TangleEnd κ)) :
    endsWinding k (s ++ s') = endsWinding k s + endsWinding k s' := by
  induction s with
  | nil => simp [endsWinding]
  | cons a s ih => simp only [List.cons_append, endsWinding, ih, add_assoc]

lemma endWinding_flip : ∀ a : TangleEnd κ, endWinding k a.flip = -endWinding k a
  | (_, true) => rfl
  | (_, false) => (neg_neg _).symm

variable {k g} {F F' : κ → UnrolledWeightModule r} (sh : ∀ c, WeightShift (F c) (F' c) (k c))

/-- The shift of the object of an end. -/
def endShift : ∀ a : TangleEnd κ, WeightShift (endObject F a) (endObject F' a) (endWinding k a)
  | (c, true) => sh c
  | (c, false) => (sh c).dual

/-- The shift of the object of a line of ends. -/
def endsShift : ∀ s : List (TangleEnd κ),
    WeightShift (endsObject F s) (endsObject F' s) (endsWinding k s)
  | [] => WeightShift.refl _
  | a :: s => (endShift sh a).tensor (endsShift s)

lemma weightDegree_endObject : ∀ {a : TangleEnd κ},
    weightDegree (QuotientAddGroup.mk (g a.1)) (F a.1) →
      weightDegree (QuotientAddGroup.mk (endDegree g a)) (endObject F a)
  | (_, true), h => h
  | (_, false), h => weightDegree_rightDual h

/-- The rebracketing of a concatenation commutes with the shifts. -/
theorem intertwines_appendIso : ∀ s s' : List (TangleEnd κ),
    Intertwines (endsShift sh (s ++ s')) ((endsShift sh s).tensor (endsShift sh s')) 1
      (tensorListAppendIso (endObject F) s s').hom (tensorListAppendIso (endObject F') s s').hom
  | [], s' => by
    have := Intertwines.inv (e := λ_ (endsObject F s')) (e' := λ_ (endsObject F' s'))
      (intertwines_leftUnitor (endsShift sh s')) one_ne_zero
    rwa [inv_one] at this
  | a :: s, s' => by
    have h := (intertwines_appendIso s s').whiskerLeft (endShift sh a)
    have h' := Intertwines.inv (e := α_ (endObject F a) (endsObject F s) (endsObject F s'))
      (e' := α_ (endObject F' a) (endsObject F' s) (endsObject F' s'))
      (intertwines_associator (endShift sh a) (endsShift sh s) (endsShift sh s')) one_ne_zero
    have := h.comp h'
    rwa [inv_one, mul_one] at this

/-- Vertical strands beside a morphism keep its factor. -/
theorem intertwines_padEnds {s t : List (TangleEnd κ)} {c : ℂ}
    (hst : endsWinding k s = endsWinding k t) {f : endsObject F s ⟶ endsObject F t}
    {f' : endsObject F' s ⟶ endsObject F' t}
    (h : Intertwines (endsShift sh s) (endsShift sh t) c f f') (l' : List (TangleEnd κ)) :
    ∀ l : List (TangleEnd κ),
      Intertwines (endsShift sh (l ++ (s ++ l'))) (endsShift sh (l ++ (t ++ l'))) c
        (padEnds F l l' f) (padEnds F' l l' f')
  | [] => by
    rw [padEnds_nil, padEnds_nil]
    have := (intertwines_appendIso sh s l').comp ((h.whiskerRight (endsShift sh l') hst).comp
      ((intertwines_appendIso sh t l').inv one_ne_zero))
    rwa [inv_one, mul_one, one_mul] at this
  | a :: l => by
    rw [padEnds_cons, padEnds_cons]
    exact (intertwines_padEnds hst h l' l).whiskerLeft (endShift sh a)

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t)}
  {G' : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F' s ⟶ endsObject F' t)}

variable (r k g) in
/-- The factor of an elementary tangle under shifts. -/
def generatorPhase : Generator κ Coupon → ℂ
  | .crossing a b true =>
      qPow r ((endWinding k a : ℂ) * endWinding k b * r * r / 2 +
        endWinding k b * r * endDegree g a)
  | .crossing a b false =>
      qPow r (-((endWinding k b : ℂ) * endWinding k a * r * r / 2 +
        endWinding k a * r * endDegree g b))
  | .cup (_, true) => 1
  | .cup (c, false) => qPow r ((k c : ℂ) * r) ^ (r - 1)
  | .cap (c, true) => qPow r ((k c : ℂ) * r) ^ (r - 1)
  | .cap (_, false) => 1
  | .coupon _ => 1

variable (r k g) in
/-- The factor of a word of slices under shifts. -/
def shiftPhase (w : List (Slice κ Coupon)) : ℂ :=
  (w.map fun x => generatorPhase r k g x.gen).prod

/-- The strands at a crossing have degrees as far as these enter the phase. -/
def HasCrossingDegrees (k : κ → ℤ) (g : κ → ℂ) (F : κ → UnrolledWeightModule r) :
    Generator κ Coupon → Prop
  | .crossing a b true =>
      k b.1 = 0 ∨ weightDegree (QuotientAddGroup.mk (g a.1)) (F a.1)
  | .crossing a b false =>
      k a.1 = 0 ∨ weightDegree (QuotientAddGroup.mk (g b.1)) (F b.1)
  | .cup _ => True
  | .cap _ => True
  | .coupon _ => True

variable (hG : ∀ ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t),
  endsWinding k s = endsWinding k t ∧
    Intertwines (endsShift sh s) (endsShift sh t) 1 (G box) (G' box))

lemma endsWinding_gen (hG : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t →
    endsWinding k s = endsWinding k t) : ∀ x : Generator κ Coupon,
      endsWinding k x.src = endsWinding k x.tgt
  | .crossing a b _ => by simp [Generator.src, Generator.tgt, endsWinding, add_comm]
  | .cup a => by simp [Generator.src, Generator.tgt, endsWinding, endWinding_flip]
  | .cap a => by simp [Generator.src, Generator.tgt, endsWinding, endWinding_flip]
  | .coupon box => hG box

lemma endWinding_eq_zero {a : TangleEnd κ} (h : k a.1 = 0) : endWinding k a = 0 := by
  obtain ⟨c, _ | _⟩ := a <;> simp_all [endWinding]

lemma intertwines_crossingMap (a b : TangleEnd κ) :
    ∀ o : Bool, HasCrossingDegrees k g F (Generator.crossing (Coupon := Coupon) a b o) →
      Intertwines ((endShift sh a).tensor (endShift sh b))
        ((endShift sh b).tensor (endShift sh a))
        (generatorPhase r k g (Generator.crossing (Coupon := Coupon) a b o))
        (crossingMap F a b o) (crossingMap F' a b o)
  | true, h => intertwines_braiding _ _ (h.imp endWinding_eq_zero weightDegree_endObject)
  | false, h => intertwines_braiding_inv _ _ (h.imp endWinding_eq_zero weightDegree_endObject)

lemma intertwines_cupMap : ∀ a : TangleEnd κ,
    Intertwines (WeightShift.refl _) ((endShift sh a).tensor (endShift sh a.flip))
      (generatorPhase r k g (Generator.cup (Coupon := Coupon) a)) (cupMap F a) (cupMap F' a)
  | (c, true) => intertwines_coevaluation (sh c)
  | (c, false) => intertwines_leftCoevaluation (sh c)

lemma intertwines_capMap : ∀ a : TangleEnd κ,
    Intertwines ((endShift sh a).tensor (endShift sh a.flip)) (WeightShift.refl _)
      (generatorPhase r k g (Generator.cap (Coupon := Coupon) a)) (capMap F a) (capMap F' a)
  | (c, true) => intertwines_leftEvaluation (sh c)
  | (c, false) => intertwines_evaluation (sh c)

include hG in
/-- An elementary tangle under shifts. -/
theorem intertwines_generator : ∀ x : Generator κ Coupon, HasCrossingDegrees k g F x →
    Intertwines (endsShift sh x.src) (endsShift sh x.tgt) (generatorPhase r k g x)
      (x.eval F G) (x.eval F' G')
  | .crossing a b o, h => by
    have h₁ := (intertwines_rightUnitor (endShift sh b)).whiskerLeft (endShift sh a)
    have h₃ := ((intertwines_rightUnitor (endShift sh a)).inv one_ne_zero).whiskerLeft
      (endShift sh b)
    have := h₁.comp ((intertwines_crossingMap sh a b o h).comp h₃)
    rwa [inv_one, mul_one, one_mul] at this
  | .cup a, _ => by
    have := (intertwines_cupMap (g := g) (Coupon := Coupon) sh a).comp
      (((intertwines_rightUnitor (endShift sh a.flip)).inv one_ne_zero).whiskerLeft (endShift sh a))
    rwa [inv_one, mul_one] at this
  | .cap a, _ => by
    have := ((intertwines_rightUnitor (endShift sh a.flip)).whiskerLeft (endShift sh a)).comp
      (intertwines_capMap (g := g) (Coupon := Coupon) sh a)
    rwa [one_mul] at this
  | .coupon box, _ => (hG box).2

include hG in
/-- The total shift is the same on all lines of a path. -/
lemma endsWinding_of_isPath : ∀ {s t : List (TangleEnd κ)} {w : List (Slice κ Coupon)},
    IsPath s w t → endsWinding k s = endsWinding k t
  | _, _, [], h => congrArg _ h
  | _, _, x :: _, h => by
    rw [← h.1, Slice.src, endsWinding_append, endsWinding_append,
      endsWinding_gen (fun _ _ b => (hG b).1), ← endsWinding_append, ← endsWinding_append]
    exact endsWinding_of_isPath h.2

include hG in
/-- **The morphism of a diagram under shifts.** -/
theorem intertwines_evalPath : ∀ {s t : List (TangleEnd κ)} {w : List (Slice κ Coupon)}
    (h : IsPath s w t), (∀ x ∈ w, HasCrossingDegrees k g F x.gen) →
      Intertwines (endsShift sh s) (endsShift sh t) (shiftPhase r k g w) (evalPath F G w h)
        (evalPath F' G' w h)
  | s, _, [], h, _ => by
    cases (show s = _ from h)
    simpa [evalPath, shiftPhase] using intertwines_id (endsShift sh s)
  | _, _, x :: w, h, hd => by
    obtain ⟨rfl, h'⟩ := h
    have hx := intertwines_padEnds sh (endsWinding_gen (fun _ _ b => (hG b).1) x.gen)
      (intertwines_generator sh hG x.gen (hd x (List.mem_cons_self ..))) x.right x.left
    have := hx.comp (intertwines_evalPath h' fun y hy => hd y (List.mem_cons_of_mem _ hy))
    simp only [evalPath, eqToHom_refl, Category.id_comp]
    have e : shiftPhase r k g (x :: w) = generatorPhase r k g x.gen * shiftPhase r k g w := by
      simp [shiftPhase]
    rw [e]
    exact this

/-- A shift by nothing, as an isomorphism. -/
lemma exists_iso_of_shift_eq_zero {X X' : UnrolledWeightModule r} {j : ℤ}
    (S : WeightShift X X' j) (hj : j = 0) :
    ∃ e : X ≅ X', ∀ x, linearMap e.hom x = S.toEquiv x := by
  subst hj
  exact ⟨S.toIso, fun _ => rfl⟩

/-- Morphisms out of an unshifted module that agree under shifts by nothing. -/
lemma eq_smul_of_intertwines_right {X Y Y' : UnrolledWeightModule r} {j : ℤ}
    {T : WeightShift Y Y' j} {c : ℂ} {f : X ⟶ Y} {f' : X ⟶ Y'}
    (h : Intertwines (WeightShift.refl X) T c f f') (e : Y ≅ Y')
    (he : ∀ y, linearMap e.hom y = T.toEquiv y) : f' = c • (f ≫ e.hom) :=
  hom_ext_linearMap (LinearMap.ext fun x => (h x).trans (congrArg (c • ·) (he _).symm))

/-- Morphisms into an unshifted module that agree under shifts by nothing. -/
lemma eq_smul_of_intertwines_left {X X' Y : UnrolledWeightModule r} {i : ℤ}
    {S : WeightShift X X' i} {c : ℂ} {f : X ⟶ Y} {f' : X' ⟶ Y}
    (h : Intertwines S (WeightShift.refl Y) c f f') (e : X ≅ X')
    (he : ∀ x, linearMap e.hom x = S.toEquiv x) : f' = c • (e.inv ≫ f) := by
  refine hom_ext_linearMap (LinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ : ∃ x, linearMap e.hom x = y :=
    ⟨linearMap e.inv y, congrArg (fun m => linearMap m y) e.inv_hom_id⟩
  show linearMap f' _ = c • linearMap f (linearMap e.inv _)
  rw [show linearMap e.inv (linearMap e.hom x) = x from
    congrArg (fun m => linearMap m x) e.hom_inv_id, he]
  exact h x

omit [r.AtLeastTwo] in
lemma shiftPhase_append (p q : List (Slice κ Coupon)) :
    shiftPhase r k g (p ++ q) = shiftPhase r k g p * shiftPhase r k g q := by
  simp [shiftPhase]

/-- A modified trace does not see a conjugation. -/
lemma trace_smul_conj {I : ObjectProperty (UnrolledWeightModule r)}
    {t : ∀ P : UnrolledWeightModule r, I P → ((P ⟶ P) →ₗ[ℂ] ℂ)} (ht : IsModifiedTrace ℂ I t)
    {A B U : UnrolledWeightModule r} (hA : I A) (hB : I B) (e : A ≅ B) (f : A ⟶ U) (f' : U ⟶ A)
    (c c' : ℂ) :
    t B hB ((c • (e.inv ≫ f)) ≫ (c' • (f' ≫ e.hom))) = c' * c * t A hA (f ≫ f') := by
  rw [Linear.smul_comp, Linear.comp_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    Category.assoc, ht.cyclic hB hA]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  ring

include hG in
/-- The trace at a line of a closed diagram is multiplied by the phase of the shifts. -/
theorem trace_evalPath_of_shift {I : ObjectProperty (UnrolledWeightModule r)}
    {t : ∀ P : UnrolledWeightModule r, I P → ((P ⟶ P) →ₗ[ℂ] ℂ)}
    (ht : IsModifiedTrace ℂ I t) {s : List (TangleEnd κ)} {p q : List (Slice κ Coupon)}
    (hp : IsPath [] p s) (hq : IsPath s q [])
    (hd : ∀ x ∈ p ++ q, HasCrossingDegrees k g F x.gen)
    (hS : I (endsObject F s)) (hS' : I (endsObject F' s)) :
    t _ hS' (evalPath F' G' q hq ≫ evalPath F' G' p hp) =
      shiftPhase r k g (p ++ q) * t _ hS (evalPath F G q hq ≫ evalPath F G p hp) := by
  obtain ⟨e, he⟩ := exists_iso_of_shift_eq_zero (endsShift sh s)
    (endsWinding_of_isPath sh hG hp).symm
  have hpi := eq_smul_of_intertwines_right (intertwines_evalPath sh hG hp
    fun x hx => hd x (List.mem_append_left _ hx)) e he
  have hqi := eq_smul_of_intertwines_left (intertwines_evalPath sh hG hq
    fun x hx => hd x (List.mem_append_right _ hx)) e he
  rw [hpi, hqi, shiftPhase_append]
  exact trace_smul_conj ht hS hS' e _ _ _ _

lemma lineSign_zero (X : UnrolledWeightModule r) (j : ℤ) (hj : j = 0) (x : X.obj) :
    lineSign X j 0 x = x := by
  subst hj
  exact LinearMap.congr_fun (f := lineSign X (0 : ℤ) 0) (g := LinearMap.id)
    (linearMap_ext_of_iSup X.property.1 fun μ x hx => by
      rw [lineSign_apply 0 0 hx]
      simp) x

/-- The dual of an identification is an identification. -/
lemma dual_toEquiv_of_eq {X X' : UnrolledWeightModule r} {j : ℤ} (S : WeightShift X X' j)
    (hj : j = 0) (h : X = X') (hx : ∀ x, S.toEquiv x = linearMap (eqToHom h) x)
    (φ : Xᘁ.obj) :
    S.dual.toEquiv φ =
      linearMap (eqToHom (congrArg (fun V : UnrolledWeightModule r => Vᘁ) h)) φ := by
  subst h
  refine S.dual_ext fun μ x _ => ?_
  show (show Module.Dual ℂ X.obj from φ) (lineSign X (-j) 0 (S.toEquiv.symm (S.toEquiv x))) =
    (show Module.Dual ℂ X.obj from φ) (S.toEquiv x)
  rw [LinearEquiv.symm_apply_apply, lineSign_zero X (-j) (by omega), hx]
  rfl

/-- The product of identifications is an identification. -/
lemma tensor_toEquiv_of_eq {X X' Y Y' : UnrolledWeightModule r} {i j : ℤ}
    (S : WeightShift X X' i) (T : WeightShift Y Y' j) (hi : i = 0) (h : X = X')
    (hx : ∀ x, S.toEquiv x = linearMap (eqToHom h) x) (h' : Y = Y')
    (hy : ∀ y, T.toEquiv y = linearMap (eqToHom h') y) (z : (X ⊗ Y).obj) :
    (S.tensor T).toEquiv z = linearMap (eqToHom (congrArg₂ (· ⊗ ·) h h')) z := by
  subst h h'
  refine LinearMap.congr_fun (f := (S.tensor T).toEquiv.toLinearMap) (g := LinearMap.id)
    (TensorProduct.ext' fun x y => ?_) z
  show S.toEquiv x ⊗ₜ[ℂ] T.toEquiv (lineSign Y (-i) 0 y) = x ⊗ₜ[ℂ] y
  rw [lineSign_zero Y (-i) (by omega), hx, hy]
  rfl

/-- A line of colours that do not shift: its shift is the identification of the objects. -/
lemma endsShift_of_eq : ∀ {s : List (TangleEnd κ)}, (∀ a ∈ s, k a.1 = 0 ∧
    ∃ h : F a.1 = F' a.1, ∀ x, (sh a.1).toEquiv x = linearMap (eqToHom h) x) →
      endsWinding k s = 0 ∧ ∃ h : endsObject F s = endsObject F' s,
        ∀ x, (endsShift sh s).toEquiv x = linearMap (eqToHom h) x
  | [], _ => ⟨rfl, rfl, fun _ => rfl⟩
  | a :: s, hs => by
    obtain ⟨⟨hk, h₁, hx₁⟩, hs'⟩ := List.forall_mem_cons.1 hs
    obtain ⟨hw, h₂, hx₂⟩ := endsShift_of_eq hs'
    have ha : ∃ h : endObject F a = endObject F' a,
        ∀ x, (endShift sh a).toEquiv x = linearMap (eqToHom h) x := by
      obtain ⟨c, _ | _⟩ := a
      · refine ⟨congrArg (fun V : UnrolledWeightModule r => Vᘁ) h₁, ?_⟩
        exact dual_toEquiv_of_eq (sh c) hk h₁ hx₁
      · exact ⟨h₁, hx₁⟩
    obtain ⟨h₃, hx₃⟩ := ha
    exact ⟨by rw [endsWinding, endWinding_eq_zero hk, hw, add_zero], congrArg₂ (· ⊗ ·) h₃ h₂,
      tensor_toEquiv_of_eq (endShift sh a) (endsShift sh s) (endWinding_eq_zero hk) h₃ hx₃ h₂ hx₂⟩

/-- Morphisms equal up to identifications agree under the shifts that are these
identifications. -/
lemma intertwines_of_toEquiv_eq {X X' Y Y' : UnrolledWeightModule r} {i j : ℤ}
    {S : WeightShift X X' i} {T : WeightShift Y Y' j} (h : X = X') (h' : Y = Y')
    (hx : ∀ x, S.toEquiv x = linearMap (eqToHom h) x)
    (hy : ∀ y, T.toEquiv y = linearMap (eqToHom h') y) {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (hf : f' = eqToHom h.symm ≫ f ≫ eqToHom h') : Intertwines S T 1 f f' := fun x => by
  subst h h'
  rw [one_smul, hx, hy, hf]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- A trace at equal objects. -/
lemma trace_congr_obj {I : ObjectProperty (UnrolledWeightModule r)}
    {t : ∀ P : UnrolledWeightModule r, I P → ((P ⟶ P) →ₗ[ℂ] ℂ)} {A B U : UnrolledWeightModule r}
    (h : A = B) (hA : I A) (hB : I B) {f : A ⟶ U} {f' : B ⟶ U} {g : U ⟶ A} {g' : U ⟶ B}
    (hf : f = eqToHom h ≫ f' ≫ 𝟙 U) (hg : g = 𝟙 U ≫ g' ≫ eqToHom h.symm) :
    t A hA (f ≫ g) = t B hB (f' ≫ g') := by
  subst h
  simp [hf, hg]

/-- **The value of a closed diagram under shifts of the colours.** -/
theorem isLevelValue_mapColours_of_shift {I : ObjectProperty (UnrolledWeightModule r)}
    (hI : IsObjectIdeal I) {t : ∀ P : UnrolledWeightModule r, I P → ((P ⟶ P) →ₗ[ℂ] ℂ)}
    (ht : IsModifiedTrace ℂ I t)
    (b : ∀ {s s' : List (TangleEnd κ)}, Coupon s s' → CouponColour (UnrolledWeightModule r)
      (s.map (Prod.map F _root_.id)) (s'.map (Prod.map F _root_.id)))
    (b' : ∀ {s s' : List (TangleEnd κ)}, Coupon s s' → CouponColour (UnrolledWeightModule r)
      (s.map (Prod.map F' _root_.id)) (s'.map (Prod.map F' _root_.id)))
    (hb : ∀ ⦃s s' : List (TangleEnd κ)⦄ (box : Coupon s s'),
      endsWinding k s = endsWinding k s' ∧ Intertwines (endsShift sh s) (endsShift sh s') 1
        (pullCoupon _root_.id F couponColour b box)
        (pullCoupon _root_.id F' couponColour b' box))
    (hmem : ∀ c, I (F c) → I (F' c)) (d : SlicedTangle κ Coupon [] [])
    (hd : ∀ x ∈ d.slices, HasCrossingDegrees k g F x.gen) {x : ℂ}
    (hx : IsLevelValue t (d.mapColours F b) x) :
    IsLevelValue t (d.mapColours F' b') (shiftPhase r k g d.slices * x) := by
  obtain ⟨s, p, q, hp, hq, hS, e, ⟨a, ha, haI⟩, rfl⟩ := hx
  obtain ⟨p₀, q₀, e₀, rfl, rfl⟩ := List.map_eq_append_iff.1 e
  obtain ⟨s₀, hp₀, hq₀⟩ := isPath_append_iff.1 (e₀ ▸ d.isPath : IsPath [] (p₀ ++ q₀) [])
  obtain rfl : s = s₀.map (Prod.map F _root_.id) := hp.tgt_unique (hp₀.mapColours F b)
  obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
  have hs' : ∃ c ∈ s₀.map (Prod.map F' _root_.id), I c.1 :=
    ⟨_, List.mem_map_of_mem ha₀, hmem _ haI⟩
  have hS' := hI.endsObject_mem hs'
  have hA : I (endsObject (_root_.id ∘ F) s₀) := endsObject_map_comp _root_.id F s₀ ▸ hS
  have hA' : I (endsObject (_root_.id ∘ F') s₀) := endsObject_map_comp _root_.id F' s₀ ▸ hS'
  refine ⟨_, _, _, hp₀.mapColours F' b', hq₀.mapColours F' b', hS',
    (congrArg (List.map _) e₀).trans List.map_append, hs', ?_⟩
  have h₁ := trace_congr_obj (t := t) (endsObject_map_comp _root_.id F s₀).symm hA hS
    (evalPath_mapColours _root_.id F couponColour b hq₀)
    (evalPath_mapColours _root_.id F couponColour b hp₀)
  have h₂ := trace_congr_obj (t := t) (endsObject_map_comp _root_.id F' s₀).symm hA' hS'
    (evalPath_mapColours _root_.id F' couponColour b' hq₀)
    (evalPath_mapColours _root_.id F' couponColour b' hp₀)
  have hsh := trace_evalPath_of_shift sh hb ht hp₀ hq₀ (e₀ ▸ hd) hA hA'
  exact (congrArg₂ (· * ·) (congrArg (shiftPhase r k g) e₀) h₁.symm).trans (hsh.symm.trans h₂)

end Canon.UnrolledWeightModule
