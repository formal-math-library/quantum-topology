import Canon.TangleGeneral.Labels.Proofs.DisjointPieces
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandCover
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandReading
import Canon.TangleGeneral.Values.Proofs.Hemispheres.GluePointed

/-!
# Theories on the band of the circle are pairs of endomorphisms

Between its poles the circle consists of two open arcs, one around each point of its equator, and
each of them is contractible.  So pointed theories on the tangles labelled there are pairs of
endomorphisms by their values at the lines through the two points, and those on a half, which is
contractible too, are endomorphisms by either value.

## Main definitions

* `TangleGeneral.Values.arcLabel c b`: the constant label at a point of the equator of the circle.
* `TangleGeneral.Values.evArc c b`: the value at the line with this label.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_lift_evArc`: **the band of the circle.**
* `TangleGeneral.Values.isWeakEquivalence_restrict_evArc`: **its halves.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite TopologicalSpace HigherCat HigherBord
open HigherTangle TangleGeneral.Slices TangleGeneral.Labels TangleGeneral.Local
open CartesianMonoidalCategory (lift)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {e n : ℕ} {X : Type} [TopologicalSpace X]
  (π : C(X, RealGrassmannian (0 + e) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (e + n)))))
  {C : NUpleSimplicialSpace.{0} (e + n)} (x : C.Obj)

/-- The values at a labelled point are natural in the piece. -/
theorem labelTheories_map_evPiece {U V : Opens X} (h : U ≤ V) (z : PathSpace π)
    (hz : pathStart π z = basePoint 0 e n) (hU : z.1.1 ∈ U) :
    (labelTheories π C x).map (homOfLE h).op ≫ evPiece π C x U z hz hU =
      evPiece π C x V z hz (h hU) :=
  pointedMapSpace.map_comp _ _ (emptyIn_homOfLE π h) _ _
    ((cancel_mono (openSub π U).ι).1 (cellBoundary_labelledPointMap z hz)) C x

end TangleGeneral.Labels

namespace TangleGeneral.Values

variable (c : ℕ)

/-- A point of the two-point sphere. -/
def sphereZeroPoint (b : Bool) : RadiusSphere 0 :=
  ⟨EuclideanSpace.single 0 (boolSign b), by cases b <;> simp⟩

/-- Its normal plane is the base plane. -/
theorem spherePlane_sphereZeroPoint (b : Bool) :
    spherePlane c 0 (sphereZeroPoint b) = basePoint 0 (c + 1) 0 := by
  have e : (sphereZeroPoint b).1 = boolSign b • (centre 0).1 := by
    ext i
    fin_cases i
    simp [sphereZeroPoint, centre]
  refine eq_basePoint ?_
  rw [toSubmodule_spherePlane, e, map_smul, Submodule.span_singleton_smul_eq
    (IsUnit.mk0 _ (by cases b <;> norm_num)), firstAxes_sup_centre]

/-- **The constant label at a point of the equator of the circle.** -/
def arcLabel (b : Bool) : PathSpace (spherePlane c 1) :=
  equatorPathLabel c 0 (sphereLabel c 0 (sphereZeroPoint b))

/-- It lies over the base plane. -/
theorem pathStart_arcLabel (b : Bool) :
    pathStart (spherePlane c 1) (arcLabel c b) = basePoint 0 (c + 1) 1 :=
  movedLabel_eq_basePoint (a := pathStart (spherePlane c 0)) (equatorPathLabel c 0)
    (pathStart_equatorPathLabel c 0) (spherePlane_sphereZeroPoint c b)

/-- The part of the circle between the poles, as an open set. -/
def bandOpen : Opens (RadiusSphere 1) :=
  ⟨bandSet 0, isOpen_ne_fun continuous_subtype_val continuous_const |>.inter
    (isOpen_ne_fun continuous_subtype_val continuous_const)⟩

/-- The arc around a point of the equator. -/
def arcPiece (b : Bool) : Opens (RadiusSphere 1) :=
  signPiece 1 ⟨{(0, b)}, Finset.singleton_nonempty _⟩

/-- The arcs are where the first coordinate has the given sign. -/
theorem mem_arcPiece {b : Bool} {p : RadiusSphere 1} :
    p ∈ arcPiece b ↔ 0 < boolSign b * p.1 0 := by
  simp [arcPiece, signPiece, signCone]

/-- Each arc contains its point. -/
theorem arcLabel_mem (b : Bool) : (arcLabel c b).1.1 ∈ arcPiece b := by
  refine mem_arcPiece.2 ?_
  change 0 < boolSign b * equatorVector 0 (sphereZeroPoint b).1 (0 : Fin 1).castSucc
  rw [equatorVector_castSucc]
  cases b <;> simp [sphereZeroPoint]

/-- The arcs are disjoint. -/
theorem arcPiece_inf : arcPiece false ⊓ arcPiece true = ⊥ :=
  Opens.ext (Set.eq_empty_of_forall_notMem fun p ⟨h₀, h₁⟩ => by
    have h₀ := mem_arcPiece.1 h₀
    have h₁ := mem_arcPiece.1 h₁
    simp at h₀ h₁
    linarith)

/-- The arcs make up the part between the poles. -/
theorem arcPiece_sup : arcPiece false ⊔ arcPiece true = bandOpen := by
  refine Opens.ext (Set.ext fun p => ?_)
  have key : p.1 0 ≠ 0 ↔ p ∈ bandSet 0 := by
    have hn : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 := by
      have := norm_eq_of_mem_sphere p
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at this
      simpa using this
    have he : Fin.last (0 + 1) = (1 : Fin 2) := rfl
    constructor
    · intro h
      constructor <;> intro e <;>
        exact h (by simpa [southPole, northPole, he] using congrArg (fun w => w 0) (e : p.1 = _))
    · intro h h0
      rw [h0, zero_pow two_ne_zero, zero_add, sq_eq_one_iff] at hn
      rcases hn with hn | hn
      · exact h.1 (PiLp.ext fun i => by fin_cases i <;> simp [southPole, h0, hn, he])
      · exact h.2 (PiLp.ext fun i => by fin_cases i <;> simp [northPole, h0, hn, he])
  refine Iff.trans ?_ key
  change p ∈ arcPiece false ∨ p ∈ arcPiece true ↔ _
  rw [mem_arcPiece, mem_arcPiece]
  simp [lt_or_lt_iff_ne]

/-- The point of an arc lies between the poles. -/
theorem arcLabel_mem_bandOpen (b : Bool) : (arcLabel c b).1.1 ∈ bandOpen := by
  rw [← arcPiece_sup]
  cases b
  exacts [Or.inl (arcLabel_mem c false), Or.inr (arcLabel_mem c true)]

variable (C : NUpleSimplicialSpace.{0} (c + 1 + 1)) (x : C.Obj)

/-- **The value at the line through a point of the equator**, of theories on the band. -/
abbrev evArc (b : Bool) : pointedMapSpace (emptyBand c 1) C x ⟶ kEnd (c + 1) C x :=
  evPiece (spherePlane c 1) C x bandOpen (arcLabel c b) (pathStart_arcLabel c b)
    (arcLabel_mem_bandOpen c b)

variable {C} (hC : IsTangleTarget (c + 1) C) (h : EvOriginEquivalence (c + 1) 1)

include hC h in
/-- **Theories on the band of the circle are pairs of endomorphisms.** -/
theorem isWeakEquivalence_lift_evArc :
    Canon.IsWeakEquivalence (lift (evArc c C x false) (evArc c C x true)) := by
  have hK : ∀ d, SSet.KanComplex (C.obj d) := fun d => hC.kanComplex d.unop
  let π := spherePlane c 1
  have := isIso_emptyIn_bot π
  have hne : ∀ b, ContractibleSpace (arcPiece b) := fun b =>
    contractibleSpace_signPiece 1 ⟨_, arcLabel_mem c b⟩
  have key : ∀ (W : Opens (RadiusSphere 1)), arcPiece false ⊔ arcPiece true = W →
      ∀ h₀ h₁, Canon.IsWeakEquivalence
        (lift (evPiece π C x W (arcLabel c false) (pathStart_arcLabel c false) h₀)
          (evPiece π C x W (arcLabel c true) (pathStart_arcLabel c true) h₁)) := by
    rintro W rfl h₀ h₁
    have hw : ∀ b, Canon.IsWeakEquivalence (evPiece π C x (arcPiece b) (arcLabel c b)
        (pathStart_arcLabel c b) (arcLabel_mem c b)) := fun b =>
      have := hne b
      (Bridge.isWeakEquivalence_iff _).2
        (isWeakEquivalence_evPiece_of_contractible π x hK (h C hC x) _ _ _ _)
    have hd := ((isExcisive_labelTheories_opens π hK hC.isNFoldSegal.1
      x).isWeakEquivalence_lift_of_disjoint arcPiece_inf
        (isWeakEquivalence_toUnit_pointedMapSpace _ x)).comp ((hw false).tensorHom (hw true))
    refine (congrArg Canon.IsWeakEquivalence ?_).mp hd
    refine (CartesianMonoidalCategory.lift_map _ _ _ _).trans ?_
    congr 1
    · exact labelTheories_map_evPiece π x _ _ _ _
    · exact labelTheories_map_evPiece π x _ _ _ _
  exact key bandOpen arcPiece_sup _ _

include hC h in
/-- **Theories on a half of the circle are endomorphisms** by the value at either point. -/
theorem isWeakEquivalence_restrict_evArc (v : RadiusSphere 1) (hv : bandSet 0 ⊆ offPole 1 v)
    (b : Bool) :
    HigherCat.IsWeakEquivalence
      (pointedPrecomp (i := emptyBand c 1)
        (j := emptyBand c 1 ≫ Local.Sub.homOfLE (labelSub_mono _ fun _ hz => hv hz))
        (Local.Sub.homOfLE (labelSub_mono _ fun _ hz => hv hz)) rfl C x ≫ evArc c C x b) := by
  let U : Opens (RadiusSphere 1) :=
    ⟨offPole 1 v, isOpen_ne_fun continuous_subtype_val continuous_const⟩
  obtain ⟨K, hK₀, hK₁⟩ := exists_contraction_offPole 1 v (mem_offPole_self 1 v)
  have : ContractibleSpace U := (contractible_iff_id_nullhomotopic _).2
    ⟨⟨v, mem_offPole_self 1 v⟩,
      ⟨{ toContinuousMap := K, map_zero_left := hK₀, map_one_left := hK₁ :
          ContinuousMap.Homotopy _ _ }.symm⟩⟩
  have e := labelTheories_map_evPiece (spherePlane c 1) x (U := bandOpen) (V := U) hv
    (arcLabel c b) (pathStart_arcLabel c b) (arcLabel_mem_bandOpen c b)
  refine (congrArg HigherCat.IsWeakEquivalence e).mpr ?_
  exact isWeakEquivalence_evPiece_of_contractible (spherePlane c 1) x
    (fun d => hC.kanComplex d.unop) (h C hC x) U _ _ _

end TangleGeneral.Values
