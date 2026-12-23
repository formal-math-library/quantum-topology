/-
Tests for the trace homomorphism on the skein algebra of graphs.
-/
import Canon.Published.Skein.GraphTrace
import Canon.Skein.SLnWeb.Trace.Sanity

/-!
# Tests for the trace homomorphism

* The class of a graph goes to its trace at the universal representation, for all paths from the
  base point, and a loop `L_γ` to the trace of the universal matrix of `γ`.  For `n > 0` this
  determines the homomorphism.
* Over an algebraically closed field of characteristic zero it gives functions in the coordinate
  ring of the character variety.
* Values: two vertices joined by three edges have the trace `6` at the trivial representation.
  Around a puncture the two directions of a loop have the traces `1` and `0` at a suitable
  representation.
-/

namespace Published.Skein

namespace GraphTraceSanity

universe u v w

open scoped MatrixGroups
open _root_.Skein FundamentalGroup Surface.PointPush

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X} {n : ℕ}
  {R : Type v} [CommRing R] {A : Type w} [CommRing A] [Algebra R A]

/-- Property. The class of a graph goes to its trace at the universal representation, for all paths
from the base point. -/
theorem universalSkeinTrace_of (D : GraphRep X n) (α : D.BasePaths x₀) :
    (universalSkeinTrace R n x₀ (GraphSkeinAlgebra.of X R n (Quot.mk _ D)) : SLRepRing R n _) =
      D.webTrace α (universalRep R n (Concat X x₀)) :=
  (skeinTrace_mk D _).trans (SLnWebTraceSanity.webTrace_eq_webTrace D _ α _)

/-- Property. At a representation `ρ` over any algebra the class of a graph has the value that is
the trace of the graph at `ρ`. -/
theorem lift_universalSkeinTrace_of (D : GraphRep X n) (α : D.BasePaths x₀)
    (ρ : Concat X x₀ →* SL(n, A)) :
    SLRepRing.lift ρ (universalSkeinTrace R n x₀ (GraphSkeinAlgebra.of X R n (Quot.mk _ D)) :
      SLRepRing R n _) = D.webTrace α ρ :=
  (lift_skeinTrace_universalRep ρ _).trans
    ((skeinTrace_mk D ρ).trans (SLnWebTraceSanity.webTrace_eq_webTrace D _ α ρ))

/-- Value. The loop `L_γ` goes to the trace of the universal matrix of `γ`. -/
theorem universalSkeinTrace_loop (γ : Concat X x₀) :
    universalSkeinTrace R n x₀ (GraphSkeinAlgebra.loop X R n γ) = characterTrace R n _ γ :=
  Subtype.ext (skeinTrace_loop γ _)

/-- Property. For `n > 0` the homomorphism is determined by its values on the loops. -/
theorem eq_universalSkeinTrace (hn : 0 < n)
    (φ : GraphSkeinAlgebra X R n →ₐ[R] characterRing R n (Concat X x₀))
    (h : ∀ γ, φ (GraphSkeinAlgebra.loop X R n γ) = characterTrace R n _ γ) :
    φ = universalSkeinTrace R n x₀ := by
  refine AlgHom.ext_of_adjoin_eq_top
    (GraphSkeinAlgebra.adjoin_range_loopGraph_eq_top X n x₀ R hn) ?_
  rintro _ ⟨γ, rfl⟩
  exact (h γ).trans (universalSkeinTrace_loop γ).symm

/-- Property. Over an algebraically closed field of characteristic zero the traces at all
representations form a function in the coordinate ring of the character variety. -/
theorem lift_universalSkeinTrace_mem_characterRing {K : Type v} [Field K] [IsAlgClosed K]
    [CharZero K] [Group.FG (Concat X x₀)] (hn : 0 < n) (a : GraphSkeinAlgebra X K n) :
    (fun ρ : Concat X x₀ →* SL(n, K) =>
      SLRepRing.lift ρ (universalSkeinTrace K n x₀ a : SLRepRing K n _)) ∈
      SLnWeb.characterRing K n (Concat X x₀) := by
  have h : (⊤ : Subalgebra K (GraphSkeinAlgebra X K n)) ≤
      (SLnWeb.characterRing K n (Concat X x₀)).comap (skeinTrace K K n x₀) := by
    rw [← GraphSkeinAlgebra.adjoin_range_loopGraph_eq_top X n x₀ K hn, Algebra.adjoin_le_iff]
    rintro _ ⟨γ, rfl⟩
    change skeinTrace K K n x₀ (GraphSkeinAlgebra.loop X K n γ) ∈ SLnWeb.characterRing K n _
    rw [show skeinTrace K K n x₀ (GraphSkeinAlgebra.loop X K n γ) = SLnWeb.traceFun K n γ from
      funext (skeinTrace_loop γ)]
    exact (SLnWeb.traceFun K n γ).2
  exact (congrArg (· ∈ SLnWeb.characterRing K n (Concat X x₀)) (funext fun ρ =>
    lift_skeinTrace_universalRep ρ a)).mpr (h Algebra.mem_top)

/-- Value. Two vertices joined by three edges have the trace `3! = 6` at the trivial
representation. -/
theorem lift_universalSkeinTrace_theta_three :
    SLRepRing.lift (1 : Concat X x₀ →* SL(3, ℤ)) (universalSkeinTrace ℤ 3 x₀
      (GraphSkeinAlgebra.of X ℤ 3 (Quot.mk _ (GraphRep.theta 3 x₀))) : SLRepRing ℤ 3 _) = 6 :=
  (lift_universalSkeinTrace_of _ (basePaths x₀ _) 1).trans
    (SLnWebTraceSanity.webTrace_theta_three x₀ _)

/-- The plane without two points is path connected. -/
theorem pathConnectedSpace_twicePuncturedPlane : PathConnectedSpace ↥twicePuncturedPlane :=
  isPathConnected_iff_pathConnectedSpace.1
    (Set.Countable.isPathConnected_compl_of_one_lt_rank
      (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num)
      ((Set.toFinite {(0 : ℂ), 1}).countable))

/-- Value. At a representation in `SL₃(ℤ)` that takes the loop around a puncture to a matrix of
trace `1`, whose inverse has trace `0`, the class of this loop has the value `1`. -/
theorem lift_universalSkeinTrace_puncture [PathConnectedSpace ↥twicePuncturedPlane]
    (ρ : Concat ↥twicePuncturedPlane pantsBase →* SL(3, ℤ))
    (h : (ρ (Concat.mk pantsLoopZero) : Matrix (Fin 3) (Fin 3) ℤ) =
      !![0, 0, 1; 1, 0, 0; 0, 1, 1]) :
    SLRepRing.lift ρ (universalSkeinTrace ℤ 3 pantsBase
      (GraphSkeinAlgebra.loop _ ℤ 3 (Concat.mk pantsLoopZero)) : SLRepRing ℤ 3 _) = 1 := by
  refine (lift_skeinTrace_universalRep ρ _).trans ?_
  rw [skeinTrace_loop, h]
  decide

/-- Value. There is a representation that tells the two directions of the loop around a puncture
apart: it gives them the values `1` and `0`. -/
theorem exists_lift_universalSkeinTrace_puncture [PathConnectedSpace ↥twicePuncturedPlane] :
    ∃ ρ : Concat ↥twicePuncturedPlane pantsBase →* SL(3, ℤ),
      SLRepRing.lift ρ (universalSkeinTrace ℤ 3 pantsBase
        (GraphSkeinAlgebra.loop _ ℤ 3 (Concat.mk pantsLoopZero)) : SLRepRing ℤ 3 _) = 1 ∧
      SLRepRing.lift ρ (universalSkeinTrace ℤ 3 pantsBase
        (GraphSkeinAlgebra.loop _ ℤ 3 (Concat.mk pantsLoopZero)⁻¹) : SLRepRing ℤ 3 _) = 0 := by
  obtain ⟨ρ, h, -⟩ := SLnWebTraceSanity.exists_rep_pants SLnWebTraceSanity.companion 1
  refine ⟨ρ, lift_universalSkeinTrace_puncture ρ (congrArg _ h), ?_⟩
  refine (lift_skeinTrace_universalRep ρ _).trans ?_
  rw [skeinTrace_loop, map_inv, h]
  decide

end GraphTraceSanity

end Published.Skein
