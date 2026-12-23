import Canon.Other.Proofs.Lemmas.QuantumInvariant.CouponPairs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereCircle

/-!
# Colours and coupons of a network with value not zero

For points with colours that are not zero and of total degree zero, and typical irrational colours
of the edges across a pair of holes and non-integral ones of the loops, one grading sphere and,
for each shift of the second edge by `0` or `± 2`, four coupons make the two pairs of coupons of
the network evaluate to a minimum and to a maximum on the second edge.

## Main definitions

* `Canon.UnrolledWeightModule.loopEnds`: the pairs of legs of loops.
* `Canon.UnrolledWeightModule.sideEnds`: the ends of the coupon that holds all points.

## Main results

* `Canon.UnrolledWeightModule.exists_hom_loopEnds`: loops keep a morphism out of `V_c` non-zero.
* `Canon.UnrolledWeightModule.exists_networkColours`: the sphere and the four coupons.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open SlicedTangle

variable {r : ℕ} [r.AtLeastTwo] {a c : ℂ}

variable (r) in
/-- The ends of loops of colours `V_j`: for each a downward leg and an upward one to its right. -/
def loopEnds (J : List ℂ) : List (TangleEnd (UnrolledWeightModule r)) :=
  J.flatMap fun j => [(highestWeightModule r j, false), (highestWeightModule r j, true)]

variable (r) in
/-- The ends of the side with the points: the edge `V_a`, the loops, the points `P` and the points
of the grading sphere of degree `k`. -/
def sideEnds (a : ℂ) (J : List ℂ) (P : List (TangleEnd (UnrolledWeightModule r))) (k : ℤ) :
    List (TangleEnd (UnrolledWeightModule r)) :=
  (highestWeightModule r a, true) :: (loopEnds r J ++ (P ++ gradingEnds r k))

/-- Two lines of ends beside one another. -/
lemma nonempty_endsObject_append_iso (s t : List (TangleEnd (UnrolledWeightModule r))) :
    Nonempty (endsObject id (s ++ t) ≅ endsObject id s ⊗ endsObject id t) :=
  ⟨tensorListAppendIso _ s t⟩

/-- A pair of legs is the product of the colour and its dual. -/
lemma nonempty_endsObject_loopEnds_cons (j : ℂ) (J : List ℂ) :
    Nonempty (endsObject id (loopEnds r (j :: J)) ≅
      (highestWeightModule r j ⊗ ((highestWeightModule r j)ᘁ : UnrolledWeightModule r)) ⊗
        endsObject id (loopEnds r J)) :=
  ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _⟩

/-- Loops put beside a non-zero morphism out of `V_c` keep it non-zero. -/
theorem exists_hom_loopEnds (ha : ∀ t : ℚ, a ≠ t) {J : List ℂ} (hJ : ∀ j ∈ J, ∀ n : ℤ, j ≠ n)
    {Y : UnrolledWeightModule r} {g : highestWeightModule r c ⟶ highestWeightModule r a ⊗ Y}
    (hg : g ≠ 0) :
    ∃ h : highestWeightModule r c ⟶ highestWeightModule r a ⊗ (endsObject id (loopEnds r J) ⊗ Y),
      h ≠ 0 := by
  induction J with
  | nil =>
    refine ⟨g ≫ _ ◁ (λ_ Y).inv, fun h => hg ?_⟩
    rwa [← cancel_mono (highestWeightModule r a ◁ (λ_ Y).inv), zero_comp]
  | cons j J ih =>
    obtain ⟨h₁, hh₁⟩ := ih fun i hi => hJ i (List.mem_cons_of_mem _ hi)
    obtain ⟨f, hf⟩ : ∃ f : highestWeightModule r a ⟶ highestWeightModule r a ⊗
        (highestWeightModule r j ⊗ ((highestWeightModule r j)ᘁ : UnrolledWeightModule r)),
        f ≠ 0 := by
      have := exists_hom_loop (r := r) (j := j) ha (hJ j List.mem_cons_self) (s := 0)
        (by simpa using NeZero.pos r)
      rwa [show a + 2 * ((0 : ℤ) : ℂ) = a by simp] at this
    obtain ⟨h, hh⟩ := exists_hom_trans (ne_intCast_of_irrational ha) f hf h₁ hh₁
    obtain ⟨i⟩ := nonempty_endsObject_loopEnds_cons (r := r) j J
    refine ⟨h ≫ _ ◁ ((α_ _ _ _).inv ≫ i.inv ▷ Y), fun h0 => hh ?_⟩
    rwa [← cancel_mono (highestWeightModule r a ◁ ((α_ (highestWeightModule r j ⊗
      ((highestWeightModule r j)ᘁ : UnrolledWeightModule r)) (endsObject id (loopEnds r J)) Y).inv ≫
        i.inv ▷ Y)), zero_comp]

/-- A line of ends with colours that are not zero is not zero. -/
lemma not_isZero_endsObject {P : List (TangleEnd (UnrolledWeightModule r))}
    (hP : ∀ p ∈ P, ¬ IsZero p.1) : ¬ IsZero (endsObject id P) := by
  induction P with
  | nil => exact fun h => one_ne_zero (α := ℂ) (congrArg
      (fun f : 𝟙_ (UnrolledWeightModule r) ⟶ 𝟙_ (UnrolledWeightModule r) => linearMap f (1 : ℂ))
      ((IsZero.iff_id_eq_zero _).1 h))
  | cons p P ih =>
    refine not_isZero_tensor ?_ (ih fun q hq => hP q (List.mem_cons_of_mem _ hq))
    obtain ⟨U, o⟩ := p
    cases o
    · have := nontrivial_of_not_isZero (hP _ List.mem_cons_self)
      intro h
      have : Subsingleton (Module.Dual ℂ U.obj) := ⟨fun x y =>
        (congrArg (fun f : (Uᘁ : UnrolledWeightModule r) ⟶ Uᘁ => linearMap f x)
          ((IsZero.iff_id_eq_zero _).1 h)).trans (congrArg
            (fun f : (Uᘁ : UnrolledWeightModule r) ⟶ Uᘁ => linearMap f y)
            ((IsZero.iff_id_eq_zero _).1 h)).symm⟩
      exact not_subsingleton (Module.Dual ℂ U.obj) this
    · exact hP _ List.mem_cons_self

/-- A non-zero morphism out of `V_b` into the strands on the left beside `S` gives a bottom pair
of coupons round a diagram of the other strands with value through `S`. -/
theorem exists_bottomPair {x : TangleEnd (UnrolledWeightModule r)} {b : ℂ}
    (hb : ∀ n : ℤ, b ≠ n) {pre v : List (TangleEnd (UnrolledWeightModule r))}
    {S : UnrolledWeightModule r} {e : endsObject id v ⟶ S} {m : S ⟶ endsObject id v}
    (he : Function.Surjective (linearMap e)) (hm : Function.Injective (linearMap m))
    {g₀ : highestWeightModule r b ⟶ endsObject id pre ⊗ S} (hg₀ : g₀ ≠ 0)
    (κ : highestWeightModule r b ≅ endsObject id [x.flip])
    (M' : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) v v)
    (hM : M'.eval id (fun _ _ f => f) = e ≫ m) :
    ∃ (B : CouponColour (UnrolledWeightModule r) [] (x :: (pre ++ v)))
      (B' : CouponColour (UnrolledWeightModule r) [] (dualEnds (pre ++ v) ++ [x.flip])),
      (bottomPair (ofGenerator (.coupon B)) (ofGenerator (.coupon B'))
          (M'.whiskerLeft pre)).eval id (fun _ _ f => f) =
        (ofGenerator (.cup x) : SlicedTangle (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r)) [] [x, x.flip]).eval id (fun _ _ f => f) := by
  let E : endsObject id (pre ++ v) ⟶ endsObject id pre ⊗ S :=
    (tensorListAppendIso (endObject id) pre v).hom ≫ endsObject id pre ◁ e
  let M : endsObject id pre ⊗ S ⟶ endsObject id (pre ++ v) :=
    endsObject id pre ◁ m ≫ (tensorListAppendIso (endObject id) pre v).inv
  have : Epi E := epi_comp' (IsIso.epi_of_iso _) (epi_whiskerLeft (endsObject id pre) he)
  have : Mono M := mono_comp' (mono_whiskerLeft (endsObject id pre) hm) (IsIso.mono_of_iso _)
  obtain ⟨Ψ, Ψ', -, hΨ⟩ := exists_contraction hb hg₀ E M
  let g : CouponColour (UnrolledWeightModule r) [x.flip] (pre ++ v) := κ.inv ≫ Ψ
  let Φ : CouponColour (UnrolledWeightModule r) (pre ++ v) [x.flip] := Ψ' ≫ κ.hom
  refine ⟨(aboveMinimum (ofGenerator (.coupon g))).eval id (fun _ _ f => f),
    (besideMinima (ofGenerator (.coupon Φ))).eval id (fun _ _ f => f),
    (eval_bottomPair_congr (eval_ofGenerator _ _ _) (eval_ofGenerator _ _ _) rfl).trans
      (eval_bottomPair_bent _ _ _ ?_)⟩
  have hmid : (M'.whiskerLeft pre).eval id (fun _ _ f => f) = E ≫ M := by
    refine (eval_whiskerLeft _ _ pre _).trans ?_
    simp only [hM, padLeft, E, M, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine (congrArg₂ (· ≫ ·) (eval_ofGenerator _ _ _) (congrArg₂ (· ≫ ·) hmid
    (eval_ofGenerator _ _ _))).trans ?_
  show (κ.inv ≫ Ψ) ≫ (E ≫ M) ≫ Ψ' ≫ κ.hom = _
  simp only [Category.assoc]
  rw [reassoc_of% hΨ]
  exact κ.inv_hom_id

/-- A non-zero morphism out of `V_b` into `t` beside the reversed `y` gives a top pair of coupons.
-/
theorem exists_topPair {x y : TangleEnd (UnrolledWeightModule r)} {b : ℂ} (hb : ∀ n : ℤ, b ≠ n)
    {t : List (TangleEnd (UnrolledWeightModule r))}
    {f : highestWeightModule r b ⟶ endsObject id (t ++ [y.flip])} (hf : f ≠ 0)
    (μ : highestWeightModule r b ≅ endsObject id [x]) :
    ∃ (A : CouponColour (UnrolledWeightModule r) [x, y] t)
      (A' : CouponColour (UnrolledWeightModule r) [y.flip, x.flip] (dualEnds t)),
      (topPair (ofGenerator (.coupon A)) (ofGenerator (.coupon A'))).eval id (fun _ _ f => f) =
        (ofGenerator (.cap x) : SlicedTangle (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r)) [x, x.flip] []).eval id (fun _ _ f => f) := by
  obtain ⟨p, hp⟩ := exists_retraction hb hf
  let h : CouponColour (UnrolledWeightModule r) [x] (t ++ [y.flip]) := μ.inv ≫ f
  let Ξ : CouponColour (UnrolledWeightModule r) (t ++ [y.flip]) [x] := p ≫ μ.hom
  refine ⟨(underMaximum (ofGenerator (.coupon h))).eval id (fun _ _ f => f),
    (bentMaximum (ofGenerator (.coupon Ξ))).eval id (fun _ _ f => f),
    (eval_topPair_congr (eval_ofGenerator _ _ _) (eval_ofGenerator _ _ _)).trans
      (eval_topPair_bent _ _ ?_)⟩
  refine (congrArg₂ (· ≫ ·) (eval_ofGenerator _ _ _) (eval_ofGenerator _ _ _)).trans ?_
  show (μ.inv ≫ f) ≫ p ≫ μ.hom = _
  simp only [Category.assoc]
  rw [reassoc_of% hp]
  exact μ.inv_hom_id

/-- Colours and coupons of the network. There is a grading sphere, with one morphism `Q` of its
strands that every Kirby colour without integral degree round them gives up to a non-zero scalar,
such that for all parameters of the edge and the loops and each shift `s` of the second edge
there are coupons `B`, `B'` on the side with the
points and `A`, `A'` on the other whose pairs are a minimum and a maximum. -/
theorem exists_networkColours (hr : 3 ≤ r) {P : List (TangleEnd (UnrolledWeightModule r))}
    (hP : ∀ p ∈ P, ¬ IsZero p.1)
    (hP0 : weightDegree (r := r) 0 (endsObject id P)) :
    ∃ (k : ℤ) (Q : CouponColour (UnrolledWeightModule r) (gradingEnds r k) (gradingEnds r k)),
      (∀ α : ℂ, (∀ n : ℤ, α ≠ n) → ∃ c : ℂ, c ≠ 0 ∧
        ((kirbyColour r α).sum fun U z => z • (encircling true (gradingEnds r k) U :
          SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval id
            (fun _ _ f => f)) = c • Q) ∧
      ∀ {a : ℂ}, (∀ t : ℚ, a ≠ t) → ∀ {j₀ j₁ : ℂ} {J J' : List ℂ},
        (∀ j ∈ j₀ :: J, ∀ n : ℤ, j ≠ n) → (∀ j ∈ j₁ :: J', ∀ n : ℤ, j ≠ n) → ∀ s : ℤ, |s| ≤ 1 →
        let x : TangleEnd (UnrolledWeightModule r) :=
          (highestWeightModule r (-(a + 2 * s)), true)
        let y : TangleEnd (UnrolledWeightModule r) := (highestWeightModule r a, true)
        ∃ (B : CouponColour (UnrolledWeightModule r) [] (x :: sideEnds r a (j₀ :: J) P k))
          (B' : CouponColour (UnrolledWeightModule r) []
            (dualEnds (sideEnds r a (j₀ :: J) P k) ++ [x.flip]))
          (A : CouponColour (UnrolledWeightModule r) [x, y] (loopEnds r (j₁ :: J')))
          (A' : CouponColour (UnrolledWeightModule r) [y.flip, x.flip]
            (dualEnds (loopEnds r (j₁ :: J')))),
          (bottomPair (ofGenerator (.coupon B)) (ofGenerator (.coupon B'))
              (((ofGenerator (.coupon Q)).whiskerLeft P).whiskerLeft
                ((highestWeightModule r a, true) :: loopEnds r (j₀ :: J)))).eval id
              (fun _ _ f => f) =
            (ofGenerator (.cup x) : SlicedTangle (UnrolledWeightModule r)
              (CouponColour (UnrolledWeightModule r)) [] [x, x.flip]).eval id (fun _ _ f => f) ∧
          (topPair (ofGenerator (.coupon A)) (ofGenerator (.coupon A'))).eval id (fun _ _ f => f) =
            (ofGenerator (.cap x) : SlicedTangle (UnrolledWeightModule r)
              (CouponColour (UnrolledWeightModule r)) [x, x.flip] []).eval id (fun _ _ f => f) := by
  obtain ⟨k', hk'⟩ := exists_periodicity_shift (r := r) hr (not_isZero_endsObject hP) hP0
  obtain ⟨k, rfl⟩ : ∃ k, k' = -k := ⟨-k', (neg_neg k').symm⟩
  obtain ⟨e, m, he, hm, hQ⟩ := exists_factor_gradingEnds (r := r) k
  refine ⟨k, e ≫ m, hQ, fun {a} ha {j₀ j₁ J J'} hJ hJ' s hs => ?_⟩
  intro x y
  set b : ℂ := a + 2 * s
  have hb : ∀ t : ℚ, b ≠ t := by simpa [b] using irrational_add ha (2 * s : ℚ)
  have hnb : ∀ t : ℚ, -b ≠ t := fun t h => hb (-t) (by push_cast; linear_combination -h)
  have hna : ∀ t : ℚ, -a ≠ t := fun t h => ha (-t) (by push_cast; linear_combination -h)
  set pre : List (TangleEnd (UnrolledWeightModule r)) :=
    (highestWeightModule r a, true) :: loopEnds r (j₀ :: J)
  -- the side with the points
  obtain ⟨g₀, hg₀⟩ := hk' ha (hJ j₀ List.mem_cons_self) s hs
  obtain ⟨g₁, hg₁⟩ := exists_hom_loopEnds ha
    (fun i hi => hJ i (List.mem_cons_of_mem _ hi)) hg₀
  let S : UnrolledWeightModule r := (periodicity r).obj ⟨-k⟩
  obtain ⟨i⟩ : Nonempty (highestWeightModule r a ⊗ (endsObject id (loopEnds r J) ⊗
      ((endsObject id P ⊗ S) ⊗ (highestWeightModule r j₀ ⊗
        ((highestWeightModule r j₀)ᘁ : UnrolledWeightModule r)))) ≅ endsObject id pre ⊗
          (endsObject id P ⊗ S)) := by
    obtain ⟨i₂⟩ := nonempty_endsObject_loopEnds_cons (r := r) j₀ J
    exact ⟨whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ β_ _ _ ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso i₂.symm _) ≪≫ (α_ _ _ _).symm⟩
  have hg₂ : g₁ ≫ i.hom ≠ 0 := fun h => hg₁ (by rwa [← cancel_mono i.hom, zero_comp])
  obtain ⟨ι⟩ := nonempty_iso_rightDual (r := r) (j := -b) (ne_intCast_of_irrational hnb)
  let e' : endsObject id (P ++ gradingEnds r k) ⟶ endsObject id P ⊗ S :=
    (tensorListAppendIso (endObject id) P (gradingEnds r k)).hom ≫ endsObject id P ◁ e
  let m' : endsObject id P ⊗ S ⟶ endsObject id (P ++ gradingEnds r k) :=
    endsObject id P ◁ m ≫ (tensorListAppendIso (endObject id) P (gradingEnds r k)).inv
  have he' : Function.Surjective (linearMap e') :=
    (LinearMap.lTensor_surjective _ he).comp (surjective_of_epi _)
  have hm' : Function.Injective (linearMap m') :=
    (injective_of_mono (tensorListAppendIso (endObject id) P (gradingEnds r k)).inv).comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ hm)
  obtain ⟨B, B', hB⟩ := exists_bottomPair (x := x) (pre := pre) (ne_intCast_of_irrational hb)
    he' hm' hg₂ (eqToIso (by rw [neg_neg]) ≪≫ ι ≪≫ (ρ_ _).symm)
    ((ofGenerator (.coupon (Coupon := CouponColour (UnrolledWeightModule r))
      (s := gradingEnds r k) (t := gradingEnds r k) (e ≫ m))).whiskerLeft P) (by
      refine (eval_whiskerLeft _ _ P _).trans ?_
      simp only [padLeft, e', m', Category.assoc]
      erw [eval_ofGenerator]
      simp only [Generator.eval]
      erw [MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc]
      rfl)
  -- the other side
  obtain ⟨f₀, hf₀⟩ := exists_hom_loop (r := r) hna (hJ' j₁ List.mem_cons_self) (s := -s)
    (by rw [abs_neg]; omega)
  obtain ⟨f₁, hf₁⟩ := exists_hom_loopEnds hna (fun i hi => hJ' i (List.mem_cons_of_mem _ hi)) hf₀
  obtain ⟨j⟩ : Nonempty (highestWeightModule r (-a) ⊗ (endsObject id (loopEnds r J') ⊗
      (highestWeightModule r j₁ ⊗ ((highestWeightModule r j₁)ᘁ : UnrolledWeightModule r))) ≅
        endsObject id (loopEnds r (j₁ :: J') ++ [y.flip])) := by
    obtain ⟨i₁⟩ := nonempty_endsObject_append_iso (loopEnds r (j₁ :: J')) [y.flip]
    obtain ⟨i₂⟩ := nonempty_endsObject_loopEnds_cons (r := r) j₁ J'
    obtain ⟨i₃⟩ := nonempty_iso_rightDual (r := r) (j := a) (ne_intCast_of_irrational ha)
    exact ⟨β_ _ _ ≪≫ tensorIso (β_ _ _ ≪≫ i₂.symm) (i₃ ≪≫ (ρ_ _).symm) ≪≫ i₁.symm⟩
  have hf₂ : f₁ ≫ j.hom ≠ 0 := fun h => hf₁ (by rwa [← cancel_mono j.hom, zero_comp])
  obtain ⟨A, A', hA⟩ := exists_topPair (x := x) (y := y) (fun n => by
    simpa using ne_intCast_of_irrational (irrational_add hna (-2 * s : ℚ)) n) hf₂
    (eqToIso (congrArg (highestWeightModule r) (by push_cast; ring)) ≪≫ (ρ_ _).symm)
  exact ⟨B, B', A, A', hB, hA⟩

end Canon.UnrolledWeightModule

end
