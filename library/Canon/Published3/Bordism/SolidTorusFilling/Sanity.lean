/-
Tests for the solid torus with boundary the torus.
-/
import Canon.Lemmas.Surface.Circle
import Canon.Published3.Bordism.SolidTorusFilling

namespace Published3

namespace SolidTorusFillingSanity

open BordismB Manifold Set SolidTorus
open scoped Manifold ContDiff

noncomputable section

/-- The underlying manifold of the filling is the solid torus, with its orientation, and the
boundary point over `(u, z)` is the point `(z, u)` of `S¹ × D²`. -/
theorem exists_diffeomorph :
    ∃ e : SolidTorus ≃ₘ^∞⟮𝓡∂ 3, (𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))⟯ filling.carrier,
      SolidTorus.orientation.Preserves filling.orientation e ∧
        ∀ u z : Circle, ∃ w : Published2.ClosedBall 2, w.val 0 = (u : ℂ).re ∧ w.val 1 = (u : ℂ).im ∧
          filling.collar (halfLineMk 0, (u, z)) = e (SolidTorus.mk z w) := by
  refine ⟨Links.OverHalfLine.diffeomorph SolidTorus, ModelChange.preserves_equiv _ _ _,
    fun u z => ⟨_, ?_, ?_, rfl⟩⟩
  · simp [Published2.ClosedBall.val, Published2.ClosedBall.mk, halfLineMk]
  · simp [Published2.ClosedBall.val, Published2.ClosedBall.mk, halfLineMk]

/-- The projection of the solid torus to its core circle. -/
def toCircle : C(filling.carrier, Circle) :=
  ⟨fun x => Prod.fst (α := Circle) (β := Published2.ClosedBall 2) x,
    continuous_fst (X := Circle) (Y := Published2.ClosedBall 2)⟩

/-- The solid torus is connected. -/
theorem connectedSpace : ConnectedSpace filling.carrier := by
  have : ConnectedSpace (Published2.ClosedBall 2) :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall 0 1).isConnected ⟨0, by simp⟩)
  exact inferInstanceAs (ConnectedSpace (Circle × Published2.ClosedBall 2))

/-- The meridian bounds a disc in the solid torus. -/
theorem exists_disc_meridian :
    ∃ D : C(Metric.closedBall (0 : ℂ) 1, filling.carrier), ∀ u : Circle,
      D ⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩ = filling.collar (halfLineMk 0, (u, 1)) := by
  have hn (w : Metric.closedBall (0 : ℂ) 1) :
      ‖Complex.orthonormalBasisOneI.repr (w : ℂ)‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 w.2
  refine ⟨⟨fun w => Links.OverHalfLine.diffeomorph SolidTorus
    (meridianDisc 1 (Published2.ClosedBall.mk _ (hn w))), ?_⟩, fun u => ?_⟩
  · exact (continuous_const (X := Metric.closedBall (0 : ℂ) 1) (y := (1 : Circle))).prodMk
      (Continuous.subtype_mk (Complex.orthonormalBasisOneI.repr.continuous.comp
        continuous_subtype_val) _)
  · refine congrArg (fun w => Links.OverHalfLine.diffeomorph SolidTorus (meridianDisc 1 w))
      (Subtype.ext ?_)
    simp [Published2.ClosedBall.mk, halfLineMk]

/-- The second coordinate of the boundary torus extends to the solid torus. -/
theorem exists_extension_longitude :
    ∃ r : C(filling.carrier, Circle), ∀ p : Circle × Circle,
      r (filling.collar (halfLineMk 0, p)) = p.2 :=
  ⟨toCircle, fun _ => rfl⟩

/-- The longitude does not bound a disc in the solid torus. -/
theorem not_exists_disc_longitude :
    ¬ ∃ D : C(Metric.closedBall (0 : ℂ) 1, filling.carrier), ∀ z : Circle,
      D ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩ =
        filling.collar (halfLineMk 0, (1, z)) := by
  rintro ⟨D, hD⟩
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  have h := ((id_nullhomotopic (Metric.closedBall (0 : ℂ) 1)).comp_right
    (toCircle.comp D)).comp_left
      ⟨fun z : Circle => ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩, by fun_prop⟩
  refine Circle.not_nullhomotopic_id ?_
  convert h using 1
  ext z
  exact congrArg (fun x => ((toCircle x : Circle) : ℂ)) (hD z).symm

end

end SolidTorusFillingSanity

end Published3
