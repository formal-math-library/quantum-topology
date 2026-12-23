import Canon.Other.Proofs.QuantumInvariant.RibbonGraph.IsotopyCategory

/-!
# Ribbon graphs side by side

The plane is squeezed onto its left and onto its right half along the first coordinate. Two sets
of framed points, or two ribbon diagrams, squeezed onto the two halves form their juxtaposition.

## Main definitions

* `Canon.SkeinObject.juxtapose`: two sets of points side by side.
* `Canon.SkeinDiagram.IsJuxtaposed`: two diagrams side by side.
-/

noncomputable section

open CategoryTheory Function
open scoped Manifold ContDiff

namespace Canon

universe u v

/-- The squeeze of the plane onto its right half for `true` and its left half for `false`. -/
def squeezePlane (right : Bool) (z : (EuclideanSpace ℝ (Fin 2))) : (EuclideanSpace ℝ (Fin 2)) :=
  !₂[bif right then Real.exp (z 0) else -Real.exp (-(z 0)), z 1]

/-- The differential of the squeeze. -/
def squeezePlaneDeriv (right : Bool) (z : (EuclideanSpace ℝ (Fin 2))) : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![
      (bif right then Real.exp (z 0) else Real.exp (-(z 0))) •
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ),
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ)])

lemma hasFDerivAt_squeezePlane (right : Bool) (z : (EuclideanSpace ℝ (Fin 2))) :
    HasFDerivAt (squeezePlane right) (squeezePlaneDeriv right z) z := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp z (hasFDerivAt_pi.2 fun i => ?_)
  have h : HasFDerivAt (fun w : (EuclideanSpace ℝ (Fin 2)) => w 0) (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0) z :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ).hasFDerivAt
  fin_cases i
  · cases right
    · simpa [Pi.neg_def] using h.neg.exp.neg
    · simpa using h.exp
  · simpa using (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ).hasFDerivAt

lemma injective_squeezePlaneDeriv (right : Bool) (z : (EuclideanSpace ℝ (Fin 2))) :
    Injective (squeezePlaneDeriv right z) := by
  refine (injective_iff_map_eq_zero (squeezePlaneDeriv right z)).2 fun x hx => ?_
  have h₀ := congrArg (fun w : (EuclideanSpace ℝ (Fin 2)) => w 0) hx
  have h₁ := congrArg (fun w : (EuclideanSpace ℝ (Fin 2)) => w 1) hx
  cases right <;> simp [squeezePlaneDeriv, Real.exp_ne_zero] at h₀ h₁ <;>
    · ext i; fin_cases i <;> assumption

lemma squeezePlane_injective : Injective fun p : Bool × (EuclideanSpace ℝ (Fin 2)) => squeezePlane p.1 p.2 := by
  rintro ⟨b, z⟩ ⟨b', z'⟩ he
  have h₀ := congrArg (fun w : (EuclideanSpace ℝ (Fin 2)) => w 0) he
  have h₁ := congrArg (fun w : (EuclideanSpace ℝ (Fin 2)) => w 1) he
  have := Real.exp_pos (z 0)
  have := Real.exp_pos (z' 0)
  have := Real.exp_pos (-(z 0))
  have := Real.exp_pos (-(z' 0))
  cases b <;> cases b' <;> simp [squeezePlane] at h₀ h₁ <;>
    first
    | (exfalso; linarith)
    | (refine Prod.ext rfl ?_; ext i; fin_cases i <;> assumption)

namespace SkeinObject

variable {V : Type u}

/-- A framed point of the plane squeezed onto one half. -/
def halfPoint (right : Bool) (p : TangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2))) : TangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2)) :=
  tangentMap (𝓡 2) (𝓡 2) (squeezePlane right) p

/-- Two sets of framed coloured points of the plane side by side: the first squeezed onto the left
half with its framings, the second onto the right one, the points of the first numbered first.


-/
def juxtapose (X Y : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2)) where
  size := X.size + Y.size
  point := Fin.append (fun i => halfPoint false (X.point i)) fun j => halfPoint true (Y.point j)
  injective_proj i j h := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i j h <;> intro j h <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j h <;> intro h <;>
      simp only [Fin.append_left, Fin.append_right] at h <;>
      have := squeezePlane_injective (a₁ := (_, _)) (a₂ := (_, _)) h <;>
      simp only [Prod.mk.injEq, Bool.false_eq_true, reduceCtorEq, false_and, true_and] at this
    · rw [X.injective_proj this]
    · rw [Y.injective_proj this]
  framing_ne_zero := by
    have key : ∀ (b : Bool) (p : TangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2))), (p.2 : (EuclideanSpace ℝ (Fin 2))) ≠ 0 →
        ((halfPoint b p).2 : (EuclideanSpace ℝ (Fin 2))) ≠ 0 := fun b p hp h0 => by
      have h : squeezePlaneDeriv b p.proj p.2 = 0 := by
        rw [← (hasFDerivAt_squeezePlane b p.proj).fderiv, ← mfderiv_eq_fderiv]
        exact h0
      exact hp (injective_squeezePlaneDeriv b p.proj (h.trans (map_zero _).symm))
    refine Fin.addCases (fun i => ?_) fun i => ?_
    · rw [Fin.append_left]; exact key _ _ (X.framing_ne_zero i)
    · rw [Fin.append_right]; exact key _ _ (Y.framing_ne_zero i)
  colour := Fin.append X.colour Y.colour
  upward := Fin.append X.upward Y.upward

end SkeinObject

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The diagram `U` is `T` and, to its right, `T'`: their union after the squeezes onto the two
halves, which keep the heights.

-/
def SkeinDiagram.IsJuxtaposed {X Y X' Y' : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))} (T : SkeinDiagram X Y)
    (T' : SkeinDiagram X' Y') (U : SkeinDiagram (X.juxtapose X') (Y.juxtapose Y')) : Prop :=
  U.picture = (T.picture.map fun z : (EuclideanSpace ℝ (Fin 2)) × ℝ => (squeezePlane false z.1, z.2)).union
    (T'.picture.map fun z : (EuclideanSpace ℝ (Fin 2)) × ℝ => (squeezePlane true z.1, z.2))

end Canon

end
