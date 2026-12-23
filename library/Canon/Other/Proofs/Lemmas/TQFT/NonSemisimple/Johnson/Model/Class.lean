import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Meridians
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PointMeridians
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.PuncturedHom

/-!
# The class of the model graph

Every homomorphism on the first homology of the standard surface without the crossings extends to
the complement of the model graph in the sphere. The values of the extension on the meridians of
the graph are those of the homomorphism on the circles round and across the holes and on the
meridians of the crossings, so it is compatible once the colours have these degrees.

## Main results

* `Canon.JohnsonModel.exists_class`, `Canon.JohnsonModel.exists_compatible_class`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.JohnsonModel

universe u v

open HandlebodyProfile (Surface)
open RegularFunction (incl)
open UnrolledWeightModule (weightDegree)

variable {l : Layout} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (C : Colouring l κ) (B : Boxes C Coupon)

lemma base_notMem_crossPoint : StandardSurface.base l.genus ∉ range (crossPoint l) := by
  rintro ⟨j, hj⟩
  have h : incl (crossPoint l j) = turn.symm (crossPlace l j) := by
    rw [← turn_incl_crossPoint, ContinuousLinearEquiv.symm_apply_apply]
  have h0 := congrArg (fun a => incl a 0) hj
  simp only [h, StandardSurface.incl_base, turn_symm_apply] at h0
  simp [crossPlace] at h0
  linarith [(Nat.cast_nonneg l.genus : (0 : ℝ) ≤ l.genus)]

/-- The value on an arc of the combination of the flows round the holes with coefficients `a`. -/
def flowValue {A : Type*} [AddCommGroup A] (a : Fin l.genus → Bool → A) : Arc l → A
  | .inl (i, m) => a i.1 m
  | .inr (.inl (s, m)) => bif s then -a ⟨l.pair, l.pair_lt⟩ m else a ⟨l.pair, l.pair_lt⟩ m
  | .inr (.inr _) => 0

lemma sum_holeFlow {A : Type*} [AddCommGroup A] (a : Fin l.genus → Bool → A) (x : Arc l) :
    ∑ i : Fin l.genus, ∑ m : Bool, holeFlow i m x • a i m = flowValue a x := by
  rcases x with ⟨⟨i, hi⟩, m⟩ | ⟨s, m⟩ | j
  · rw [Fintype.sum_eq_single i fun i' h => by simp [holeFlow, h.symm]]
    cases m <;> simp [holeFlow, flowValue]
  · rw [Fintype.sum_eq_single ⟨l.pair, l.pair_lt⟩ fun i' h => by
      simp [holeFlow, show i'.1 ≠ l.pair from Fin.val_ne_iff.2 h]]
    cases s <;> cases m <;> simp [holeFlow, flowValue]
  · simp [holeFlow, flowValue]

/-- The combinations of the cycles of the graph give classes with prescribed values: a value at
each circle, at each hole in the spine and in the mirror and at each point, these last with sum
zero. -/
theorem exists_class_of_values {A : Type*} [AddCommGroup A] (b : Fin l.genus → A)
    (a : Fin l.genus → Bool → A) (c : Fin l.points → A) (hc : ∑ j, c j = 0) :
    ∃ θ : singularHomology 1 ↥(toSphereThree '' (graph C B).1.image)ᶜ →+ A,
      (∀ i γ, IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' (graph C B).1.image)
          (fun t => toSphereThree ((graph C B).1.curve (.inl i) t))
          ((graph C B).1.domain (.inl i)) γ →
        θ (loopHomologyClass γ) = b i) ∧
      ∀ x γ, IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' (graph C B).1.image)
          (fun t => toSphereThree ((graph C B).1.curve (.inr (Fintype.equivFin (Arc l) x)) t))
          ((graph C B).1.domain (.inr (Fintype.equivFin (Arc l) x))) γ →
        θ (loopHomologyClass γ) = dirSign C x • (flowValue a x +
          ∑ j, (if x = .inr (.inr j) then (1 : ℤ) else 0) • c j) := by
  classical
  choose R hR using exists_hom_ringCycle C B
  choose H hH using exists_hom_holeCycle C B
  choose Q hQ using fun j : Fin l.points =>
    exists_hom_pointCycle C B j ⟨l.points - 1, by have := j.2; omega⟩
  refine ⟨(∑ i, (zmultiplesHom A (b i)).comp (R i)) +
    (∑ i, ∑ m, (zmultiplesHom A (a i m)).comp (H i m)) +
    ∑ j, (zmultiplesHom A (c j)).comp (Q j), fun i γ hγ => ?_, fun x γ hγ => ?_⟩ <;>
  simp only [AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
    zmultiplesHom_apply]
  · have e1 : ∀ j, R j (loopHomologyClass γ) = if i = j then 1 else 0 := fun j =>
      (hR j _ γ hγ).trans
        (if_congr ⟨fun h => Sum.inl.inj h, fun h => congrArg Sum.inl h⟩ rfl rfl)
    have e2 : ∀ j m, H j m (loopHomologyClass γ) = 0 := fun j m => hH j m _ γ hγ
    have e3 : ∀ j, Q j (loopHomologyClass γ) = 0 := fun j => hQ j _ γ hγ
    simp [e1, e2, e3]
    exact (Fintype.sum_eq_single i fun j h => if_neg h.symm).trans (if_pos rfl)
  · have hx : arcOf C B (Fintype.equivFin (Arc l) x) = x := Equiv.symm_apply_apply _ _
    have e1 : ∀ j, R j (loopHomologyClass γ) = 0 := fun j => (hR j _ γ hγ).trans (if_neg nofun)
    have e2 : ∀ j m, H j m (loopHomologyClass γ) = dirSign C x * holeFlow j m x :=
      fun j m => (hH j m _ γ hγ).trans (by
        show dirSign C (arcOf C B _) * holeFlow _ _ (arcOf C B _) = _
        rw [hx])
    have e3 : ∀ j : Fin l.points, Q j (loopHomologyClass γ) = dirSign C x *
        ((if x = .inr (.inr j) then 1 else 0) -
          if x = .inr (.inr ⟨l.points - 1, by have := j.2; omega⟩) then 1 else 0) :=
      fun j => (hQ j _ γ hγ).trans (by
        show dirSign C (arcOf C B _) * ((if arcOf C B _ = _ then (1 : ℤ) else 0) -
          if arcOf C B _ = _ then (1 : ℤ) else 0) = _
        rw [hx])
    simp only [e1, e2, e3, zero_smul, Finset.sum_const_zero, zero_add, mul_smul, sub_smul,
      ← Finset.smul_sum, Finset.sum_sub_distrib, ← smul_add, sum_holeFlow]
    rcases Nat.eq_zero_or_pos l.points with hn | hn
    · have : IsEmpty (Fin l.points) := ⟨fun j => by have := j.2; omega⟩
      simp
    · congr 1
      rw [add_right_inj, sub_eq_self]
      have h0 : ∑ j, (if x = .inr (.inr ⟨l.points - 1, by omega⟩) then (1 : ℤ) else 0) • c j =
          0 := by
        rw [← Finset.smul_sum, hc, smul_zero]
      exact h0

/-- Every homomorphism on the first homology of the surface without the crossings extends to the
complement of the graph, with its values on the circles round the holes, across them and round
the crossings on the meridians of the circles, legs and points. -/
theorem exists_class {A : Type*} [AddCommGroup A]
    (φ : singularHomology 1 ↥(range (crossPoint l))ᶜ →+ A) :
    ∃ θ : singularHomology 1 ↥(toSphereThree '' (graph C B).1.image)ᶜ →+ A,
      (∀ e : C(↥(range (crossPoint l))ᶜ, ↥(toSphereThree '' (graph C B).1.image)ᶜ),
        (∀ y, (e y : SphereThree) = param l.genus y) →
          ∀ z, θ (singularHomologyMap 1 e z) = φ z) ∧
      (∀ i γ, IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' (graph C B).1.image)
          (fun t => toSphereThree ((graph C B).1.curve (.inl i) t))
          ((graph C B).1.domain (.inl i)) γ →
        θ (loopHomologyClass γ) = φ (loopHomologyClass (holeLoop l i))) ∧
      ∃ μ : Fin l.points → C(Circle, ↥(range (crossPoint l))ᶜ),
        (∀ j, IsPointMeridian (surface l.genus) (range (crossPoint l)) (crossPoint l j) (μ j)) ∧
        ∀ x γ, IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' (graph C B).1.image)
            (fun t => toSphereThree ((graph C B).1.curve (.inr (Fintype.equivFin (Arc l) x)) t))
            ((graph C B).1.domain (.inr (Fintype.equivFin (Arc l) x))) γ →
          θ (loopHomologyClass γ) = dirSign C x • (flowValue (fun i m =>
              bif m then -φ (loopHomologyClass (legLoop l i))
              else φ (loopHomologyClass (legLoop l i))) x +
            ∑ j, (if x = .inr (.inr j) then (1 : ℤ) else 0) • φ (loopHomologyClass (μ j))) := by
  classical
  have : ConnectedSpace (surface l.genus).carrier :=
    inferInstanceAs (ConnectedSpace (Surface l.genus))
  obtain ⟨μ, hμ, hsum, -⟩ := exists_pointMeridians (S := surface l.genus) (crossPoint l)
    (crossPoint_injective l)
  obtain ⟨θ, hb, hθ⟩ := exists_class_of_values C B
    (fun i => φ (loopHomologyClass (holeLoop l i)))
    (fun i m => bif m then -φ (loopHomologyClass (legLoop l i))
      else φ (loopHomologyClass (legLoop l i)))
    (fun j => φ (loopHomologyClass (μ j))) ((map_sum φ _ _).symm.trans
      ((congrArg φ hsum).trans (map_zero φ)))
  refine ⟨θ, fun e he z => ?_, hb, μ, hμ, hθ⟩
  suffices h : θ.comp (singularHomologyMap 1 e) - φ = 0 from
    sub_eq_zero.1 (DFunLike.congr_fun h z)
  refine StandardSurface.hom_eq_zero_of_circles (finite_range _) base_notMem_crossPoint _ ?_ ?_ ?_
  · rintro p ⟨j, rfl⟩
    obtain ⟨ψ, hloc, hinj, hor, hP, h0, hw⟩ := hμ j
    refine ⟨ψ, (IsLocalDiffeomorph.isLocalHomeomorph hloc).isOpenEmbedding_of_injective hinj, h0,
      fun x hx => (hP x).1 hx, μ j, hw, sub_eq_zero.2 ?_⟩
    obtain ⟨ν, hν, heq⟩ := exists_meridian_point C B j e he (hμ j)
    refine ((congrArg θ ((singularHomologyMap_loopHomologyClass e (μ j)).trans heq)).trans
      ((map_zsmul θ _ _).trans (congrArg _ (hθ _ ν hν)))).trans ?_
    cases hd : (arcEnd C (.inr (.inr j))).2 <;> simp [flowValue, dirSign, hd]
  · intro k hk
    refine ⟨holeLoop l ⟨k, hk⟩, incl_holeLoop_exp l _, sub_eq_zero.2 ?_⟩
    obtain ⟨ν, hν, heq⟩ := exists_meridian_holeLoop C B ⟨k, hk⟩ e he
    exact (congrArg θ ((singularHomologyMap_loopHomologyClass e _).trans heq)).trans (hb _ ν hν)
  · intro k hk
    refine ⟨legLoop l ⟨k, hk⟩, legLoop_exp l _, sub_eq_zero.2 ?_⟩
    obtain ⟨ν, hν, heq⟩ := exists_meridian_legLoop C B ⟨k, hk⟩ e he
    refine ((congrArg θ ((singularHomologyMap_loopHomologyClass e _).trans heq)).trans
      ((map_zsmul θ _ _).trans (congrArg _ (hθ _ ν hν)))).trans ?_
    by_cases hp : k = l.pair
    · subst hp
      cases hd : (arcEnd C (.inr (.inl (true, false)))).2 <;>
        simp [legArc, dirSign, flowValue, hd]
    · cases hd : (arcEnd C (.inl (⟨⟨k, hk⟩, hp⟩, false))).2 <;>
        simp [legArc, hp, dirSign, flowValue, hd]

variable {r : ℕ} [r.AtLeastTwo]

/-- A homomorphism on the first homology of the surface without the crossings with the degrees of
the colours as values extends to a compatible class on the complement of the graph. -/
theorem exists_compatible_class (C : Colouring l (UnrolledWeightModule r))
    (B : Boxes C (CouponColour (UnrolledWeightModule r)))
    (φ : singularHomology 1 ↥(range (crossPoint l))ᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hleft : ∀ i, weightDegree (if (C.left i).2 then φ (loopHomologyClass (legLoop l i))
      else -φ (loopHomologyClass (legLoop l i))) (C.left i).1)
    (hright : weightDegree (if C.right.2 then -φ (loopHomologyClass (legLoop l ⟨l.pair, l.pair_lt⟩))
      else φ (loopHomologyClass (legLoop l ⟨l.pair, l.pair_lt⟩))) C.right.1)
    (hpoint : ∀ j μ, IsPointMeridian (surface l.genus) (range (crossPoint l)) (crossPoint l j) μ →
      weightDegree (if (C.point j).2 then φ (loopHomologyClass μ)
        else -φ (loopHomologyClass μ)) (C.point j).1)
    (hcircle : ∀ i, weightDegree (φ (loopHomologyClass (holeLoop l i))) (C.circle i)) :
    ∃ θ : singularHomology 1 ↥(SpaceRibbonGraph.inSphere (graph C B)).imageᶜ →+
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (SpaceRibbonGraph.sphereTriple (graph C B) θ).IsCompatible ∧
      ∀ e : C(↥(range (crossPoint l))ᶜ, ↥(SpaceRibbonGraph.inSphere (graph C B)).imageᶜ),
        (∀ y, (e y : SphereThree) = param l.genus y) →
          ∀ z, θ (singularHomologyMap 1 e z) = φ z := by
  classical
  suffices key : ∀ K : Set SphereThree, K = toSphereThree '' (graph C B).1.image →
      ∃ θ : singularHomology 1 ↥Kᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
        (∀ (s : (graph C B).1.Strand) (γ : C(Circle, ↥Kᶜ)),
          IsMeridianLoop (ManifoldOrientation.sphere 3) K
            (fun t => toSphereThree ((graph C B).1.curve s t)) ((graph C B).1.domain s) γ →
          weightDegree (θ (loopHomologyClass γ)) ((graph C B).1.strandColour s)) ∧
        ∀ e : C(↥(range (crossPoint l))ᶜ, ↥Kᶜ),
          (∀ y, (e y : SphereThree) = param l.genus y) →
            ∀ z, θ (singularHomologyMap 1 e z) = φ z by
    obtain ⟨θ, hdeg, he⟩ := key (SpaceRibbonGraph.inSphere (graph C B)).image
      (EmbeddedRibbonGraph.image_map ..)
    refine ⟨θ, fun s γ hγ => ?_, he⟩
    rcases s with i | i <;> exact hdeg _ γ hγ
  rintro K rfl
  obtain ⟨θ, he, hb, μ, hμ, hθ⟩ := exists_class C B φ
  refine ⟨θ, fun s γ hγ => ?_, he⟩
  rcases s with i | k
  · rw [hb i γ hγ]
    exact hcircle i
  obtain ⟨x, rfl⟩ := (Fintype.equivFin (Arc l)).surjective k
  rw [hθ x γ hγ]
  show weightDegree _ (arcEnd C ((Fintype.equivFin (Arc l)).symm (Fintype.equivFin (Arc l) x))).1
  rw [Equiv.symm_apply_apply]
  rcases x with ⟨⟨i, hi⟩, m⟩ | ⟨s, m⟩ | j
  · have := hleft i
    cases hd : (C.left i).2 <;> cases m <;>
      simpa [dirSign, flowValue, arcEnd, Colouring.legEnd, TangleEnd.flip, hd] using this
  · cases s
    · have := hleft ⟨l.pair, l.pair_lt⟩
      cases hd : (C.left ⟨l.pair, l.pair_lt⟩).2 <;> cases m <;>
        simpa [dirSign, flowValue, arcEnd, Colouring.legEnd, TangleEnd.flip, hd] using this
    · cases hd : C.right.2 <;> cases m <;>
        simpa [dirSign, flowValue, arcEnd, Colouring.legEnd, TangleEnd.flip, hd] using hright
  · have := hpoint j (μ j) (hμ j)
    cases hd : (C.point j).2 <;>
      simpa [dirSign, flowValue, arcEnd, hd] using this

end Canon.JohnsonModel

end
