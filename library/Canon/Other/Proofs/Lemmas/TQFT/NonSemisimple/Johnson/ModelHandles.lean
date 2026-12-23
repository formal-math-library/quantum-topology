import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelClassHom
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelDecoration
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelNetwork
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelTwist
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Class
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.EncircledDrawing

/-!
# The handle sites of a decorated surface with a bounding pair

A decorated surface with an irrational class and a bounding pair of genus one is placed in the
model, and for each shift of the second edge of the pair there are colours, coupons and a class
for which the box round the last legs is a site of the handle of a grading sphere and the model,
with the circle of the box, has a value that is not zero.

## Main results

* `Canon.JohnsonModel.exists_handleSites`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open UnrolledWeightModule
open DecoratedSurface (gradingSlots gradingSphere)
open SphereHandle (IsHandleSite)

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r}

namespace ModelPlacement

variable {l : Layout} {k : ℤ} (M : ModelPlacement S l k)

/-- A compatible class that makes the box a handle site, for colours of the degrees of the class
of the surface. -/
theorem exists_site {a : ℂ} {s : ℤ} {j β : Fin l.genus → ℂ}
    {φ : singularHomology 1 ↥(range (crossPoint l))ᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (ha : weightDegree (-φ (loopHomologyClass (legLoop l ⟨l.pair, l.pair_lt⟩)))
      (highestWeightModule r a))
    (hj : ∀ i, weightDegree (-φ (loopHomologyClass (legLoop l i))) (highestWeightModule r (j i)))
    (hβ : ∀ i, φ (loopHomologyClass (holeLoop l i)) = QuotientAddGroup.mk (β i))
    (h₁ : ∀ (i : Fin S.numPoints) (μ : C(Circle, ↥(range (crossPoint l))ᶜ)),
      IsPointMeridian (surface l.genus) (range (crossPoint l)) (crossPoint l (M.index i)) μ →
        weightDegree (if S.sign i then -φ (loopHomologyClass μ) else φ (loopHomologyClass μ))
          (S.colour i))
    (h₂ : ∀ (i : Fin (gradingSlots k).length) (μ : C(Circle, ↥(range (crossPoint l))ᶜ)),
      IsPointMeridian (surface l.genus) (range (crossPoint l)) (crossPoint l (M.slotIndex i)) μ →
        weightDegree (if (gradingSphere r k).sign i then -φ (loopHomologyClass μ)
          else φ (loopHomologyClass μ)) ((gradingSphere r k).colour i))
    {c : Fin l.genus → UnrolledWeightModule r} (hc : ∀ i, c i ∈ (kirbyColour r (β i)).support)
    (B : Boxes (networkColouring l a s j M.ends c) (CouponColour (UnrolledWeightModule r))) :
    ∃ θ : singularHomology 1
          ↥(SpaceRibbonGraph.inSphere (graph (networkColouring l a s j M.ends c) B)).imageᶜ →+
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (SpaceRibbonGraph.sphereTriple (graph (networkColouring l a s j M.ends c) B) θ).IsCompatible ∧
      ∀ e : C(↥(range (crossPoint l))ᶜ,
          ↥(SpaceRibbonGraph.inSphere (graph (networkColouring l a s j M.ends c) B)).imageᶜ),
        (∀ y, (e y : SphereThree) = param l.genus y) →
          ∀ z, θ (singularHomologyMap 1 e z) = φ z := by
  refine exists_compatible_class _ B φ (fun i => ?_) ha (fun i μ hμ => ?_) fun i => ?_
  · by_cases hi : i.1 = l.pair
    · obtain rfl : i = ⟨l.pair, l.pair_lt⟩ := Fin.ext hi
      simpa [networkColouring] using weightDegree_shift ha s
    · simpa [networkColouring, hi] using hj i
  · by_cases hi : i.1 < S.numPoints
    · obtain ⟨i, rfl⟩ : ∃ i', i = M.index i' := ⟨⟨i, hi⟩, rfl⟩
      have h := h₁ _ μ hμ
      simp only [networkColouring, M.ends_index]
      cases hσ : S.sign i <;> simpa [hσ] using h
    · have hi' : i.1 - S.numPoints < (gradingSlots k).length := by
        have := i.2
        have := M.points_eq
        omega
      obtain ⟨i, rfl⟩ : ∃ i', i = M.slotIndex i' :=
        ⟨⟨i.1 - S.numPoints, hi'⟩, Fin.ext (Nat.add_sub_cancel' (not_lt.1 hi)).symm⟩
      have h := h₂ _ μ hμ
      simp only [networkColouring, M.ends_slotIndex]
      cases hσ : (gradingSphere r k).sign i <;> simpa [hσ] using h
  · rw [hβ]
    exact weightDegree_of_mem_support_kirbyColour (hc i)

end ModelPlacement

/-- **The handle sites.** A surface with an irrational class and a bounding pair of genus one has a
degree of a grading sphere, a place in the model with the bands on the bands across the hole of the
pair, and a parameter of the first edge such that for each shift of the second edge some colours,
coupons and class give a site for the handle and a value that is the phase times a non-zero
number. -/
theorem exists_handleSites (hr : 3 ≤ r) {g : ℕ} (hg : 3 ≤ g)
    (hS : IsSurfaceOfType g 0 S.surface.carrier)
    (hcolour : ∀ i, ¬ CategoryTheory.Limits.IsZero (S.colour i)) (hω : S.IsIrrational)
    {ea eb : ℝ × ℝ → S.surface.carrier}
    (hab : IsBoundingPair S.surface.orientation S.points 1 ea eb)
    (hea : Disjoint (range ea) (range S.basePoint))
    (heb : Disjoint (range eb) (range S.basePoint)) :
    ∃ (k : ℤ) (phase : ℂ → ℂ) (l : Layout) (M : ModelPlacement S l k) (τ : Bool),
      (∀ α : ℂ, (∀ n : ℤ, α ≠ n) → phase α ≠ 0) ∧
      (∀ x, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
        M.toModel (ea (x, t)) = discBand l.genus l.pair (!τ) (x, t) ∧
          M.toModel (eb (x, t)) = discBand l.genus l.pair τ (x, t)) ∧
      ∃ a : ℂ, (∀ t : ℚ, a ≠ t) ∧ ∀ s : ℤ, |s| ≤ 1 →
        ∃ (j : Fin l.genus → ℂ) (c : Fin l.genus → UnrolledWeightModule r)
          (B : Boxes (networkColouring l a s j M.ends c) (CouponColour (UnrolledWeightModule r)))
          (θ : singularHomology 1
              ↥(SpaceRibbonGraph.inSphere (graph (networkColouring l a s j M.ends c) B)).imageᶜ →+
            ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (weight : ℂ),
          IsHandleSite S k (graph (networkColouring l a s j M.ends c) B) θ (level l.genus)
              (param l.genus ∘ M.toModel) (boxMap (boxMid l k) (boxStep l k)) M.disc ∧
            weight ≠ 0 ∧
            ∀ α : ℂ, (∀ n : ℤ, α ≠ n) →
              SpaceRibbonGraph.valueWithLoops (graph (networkColouring l a s j M.ends c) B)
                M.knot.toFramedLink (fun _ => kirbyColour r α) = phase α * weight := by
  have : ConnectedSpace S.surface.carrier := hS.connectedSpace
  obtain ⟨k, phase, hphase, hweight⟩ := exists_modelWeight hr
    (DecoratedSurface.not_isZero_of_mem_pointEnds hcolour)
    (DecoratedSurface.weightDegree_pointEnds (S := S))
  obtain ⟨p, hp, τ, W, φ, hgen, -, -, hφ, hbands, hpts, hbase⟩ :=
    exists_layout_transfer hS (by omega) (Nat.le_add_right S.numPoints (gradingSlots k).length)
      hab hea heb
  let l : Layout := ⟨g, p, S.numPoints + (gradingSlots k).length, hp⟩
  let M : ModelPlacement S l k :=
    { toModel := φ
      isOrientationPreserving := hφ
      points_eq := rfl
      apply_point := hpts
      apply_basePoint := hbase }
  refine ⟨k, phase, l, M, τ, hphase, hbands, ?_⟩
  obtain ⟨φ₁, h₁, h₂, h₃, h₄⟩ := M.exists_classHom
  obtain ⟨a, j, β, ha, hj, hβ, hda, hdj, hdβ⟩ := M.exists_degreeParameters hω h₃
  refine ⟨a, ha, fun s hs => ?_⟩
  have hp0 : 0 < p ∧ p + 1 < g := by cases τ <;> simp at hgen <;> omega
  obtain ⟨B, hB⟩ := hweight hp0.1 hp0.2 ha hj s hs M.ends M.ofFn_ends
  obtain ⟨c, hc, weight, hw0, hvalue⟩ := hB β hβ
  obtain ⟨θ, hθ, hres⟩ := M.exists_site hda hdj hdβ h₁ h₂ hc (B c)
  obtain ⟨houter, hinner⟩ := h₄ (B c) hres
  refine ⟨j, c, B c, θ, weight, M.isHandleSite (B c) M.ends_index M.ends_slotIndex hθ houter hinner,
    hw0, hvalue M.knot.toFramedLink rfl (M.knot.toFramedLink_image_eq.symm ▸
      M.disjoint_knot_graph (B c))
      fun u i => ?_⟩
  have hlen : S.pointEnds.length = S.numPoints := by simp [DecoratedSurface.pointEnds]
  exact exists_isDrawing_boxKnot (B c) M.onTopSheet.width_pos M.ofFn_ends
    (fun j hj => M.pointTrack_le (hlen ▸ hj))
    (fun j hj => M.abs_pointTrack_sub_le (hlen ▸ hj) j.2)
    M.onTopSheet.left_le M.onTopSheet.le_right _ u i

end Canon.JohnsonModel

end
