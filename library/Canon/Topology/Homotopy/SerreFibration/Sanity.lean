import Canon.Lemmas.Supplements.HomotopyLifting
import Canon.Topology.Category.DeltaGenerated
import Canon.Topology.Category.DeltaGenerated.Quillen.Cube
import Canon.Topology.Homotopy.SerreFibration
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for Serre fibrations

* A projection of a product, the map to a point and a covering map are Serre fibrations, and so
  is a composite of two of them.
* A Serre fibration lifts paths from any point of the fibre, so the inclusion of the endpoint
  of the interval is none, and a Serre fibration onto a path connected space with a non-empty
  total space is surjective.
* To lift paths is not enough: the projection of the plane without the origin onto a line lifts
  them from any point over their start, and is no Serre fibration.
* Only homotopies of cubes are asked for: a comb with leaning teeth over the interval is a Serre
  fibration, though it does not lift every homotopy of a convergent sequence, so that it is no
  Hurewicz fibration.
* The notion is the one used for the model structure on Δ-generated spaces.
-/

namespace ContinuousMap.SerreFibrationSanity

open scoped unitInterval Topology

variable {E B X Y : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace Y]

/-- The projection of a product. -/
theorem fst_isSerreFibration : (ContinuousMap.fst : C(X × Y, X)).IsSerreFibration :=
  fun _ g H hH => ⟨H.prodMk (ContinuousMap.snd.comp (g.comp ContinuousMap.fst)),
    fun c => Prod.ext (hH c) rfl, rfl⟩

/-- The map to a point. -/
theorem const_punit_isSerreFibration :
    (ContinuousMap.const X PUnit.unit : C(X, PUnit)).IsSerreFibration :=
  fun _ g _ _ => ⟨g.comp ContinuousMap.fst, fun _ => rfl, Subsingleton.elim _ _⟩

/-- The composite of two Serre fibrations. -/
theorem comp_isSerreFibration {p : C(E, B)} {q : C(B, X)} (hp : p.IsSerreFibration)
    (hq : q.IsSerreFibration) : (q.comp p).IsSerreFibration := by
  intro n g H hH
  obtain ⟨G, hG₀, hG⟩ := hq n (p.comp g) H hH
  obtain ⟨L, hL₀, hL⟩ := hp n g G hG₀
  exact ⟨L, hL₀, by rw [ContinuousMap.comp_assoc, hL, hG]⟩

/-- A covering map. -/
theorem isSerreFibration_of_isCoveringMap {p : C(E, B)} (hp : IsCoveringMap p) :
    p.IsSerreFibration := by
  intro n g H hH
  let K : C(I × (I^(Fin n)), B) := H.comp ContinuousMap.prodSwap
  have h0 : ∀ c, K (0, c) = p (g c) := hH
  exact ⟨(hp.liftHomotopy K g h0).comp ContinuousMap.prodSwap,
    fun c => hp.liftHomotopy_zero K g h0 c,
    ContinuousMap.ext fun q => congrFun (hp.liftHomotopy_lifts K g h0) (q.2, q.1)⟩

/-- The covering of the circle by the line. -/
theorem isSerreFibration_coe_circle :
    (⟨((↑) : ℝ → UnitAddCircle), continuous_quotient_mk'⟩ : C(ℝ, UnitAddCircle)).IsSerreFibration :=
  isSerreFibration_of_isCoveringMap (AddCircle.isCoveringMap_coe (1 : ℝ))

/-- A Serre fibration lifts paths from any point over their start. -/
theorem exists_path_lift {p : C(E, B)} (hp : p.IsSerreFibration) (e : E) (γ : C(I, B))
    (h : γ 0 = p e) : ∃ δ : C(I, E), δ 0 = e ∧ p.comp δ = γ := by
  obtain ⟨G, hG₀, hG⟩ := hp 0 (ContinuousMap.const _ e) (γ.comp ContinuousMap.snd) fun _ => h
  exact ⟨G.comp ((ContinuousMap.const I fun i => i.elim0).prodMk (ContinuousMap.id I)),
    hG₀ _, ContinuousMap.ext fun t => DFunLike.congr_fun hG (_, t)⟩

/-- The inclusion of an endpoint of the interval is not a Serre fibration. -/
theorem not_isSerreFibration_endpoint :
    ¬ (ContinuousMap.const PUnit (0 : I) : C(PUnit, I)).IsSerreFibration := fun hp => by
  obtain ⟨δ, -, hδ⟩ := exists_path_lift hp PUnit.unit (ContinuousMap.id I) rfl
  exact zero_ne_one (α := I) (DFunLike.congr_fun hδ 1)

/-- Onto a path connected space a Serre fibration with a point is surjective. -/
theorem surjective_of_pathConnected {p : C(E, B)} (hp : p.IsSerreFibration) [Nonempty E]
    [PathConnectedSpace B] : Function.Surjective p := fun b => by
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨γ⟩ := PathConnectedSpace.joined (p e) b
  obtain ⟨δ, -, hδ⟩ := exists_path_lift hp e γ.toContinuousMap γ.source
  exact ⟨δ 1, (DFunLike.congr_fun hδ 1).trans γ.target⟩

/-- The first coordinate on the plane without the origin lifts every path from any point over its
start, but some homotopy of an interval does not lift: it is not a Serre fibration. -/
theorem not_isSerreFibration_puncturedPlane :
    ¬ (⟨fun v => v.1.1, by fun_prop⟩ : C({v : ℝ × ℝ // v ≠ 0}, ℝ)).IsSerreFibration := fun hp => by
  obtain ⟨g, H, h, hn⟩ := Supplements.HomotopyLifting.exists_square_not_lift_puncturedPlane
  obtain ⟨G, h0, hG⟩ := hp 1 g H h
  exact hn ⟨G, h0, DFunLike.congr_fun hG⟩

/-- The segment `y = 0` and the segments `y = x + 1 / (n + 1)` over the unit interval, together a
subspace of the plane, are a Serre fibration over the interval. -/
theorem isSerreFibration_leaningComb :
    (⟨fun v => ⟨v.1.1, v.2.1⟩, by fun_prop⟩ :
      C({v : ℝ × ℝ // v.1 ∈ I ∧ (v.2 = 0 ∨ ∃ n : ℕ, v.2 = v.1 + 1 / (n + 1))},
        I)).IsSerreFibration :=
  fun n g H hH => by
    obtain ⟨G, h0, hG⟩ := Supplements.HomotopyLifting.exists_lift_leaningComb g H fun c =>
      congrArg Subtype.val (hH c)
    exact ⟨G, h0, ContinuousMap.ext fun c => Subtype.ext (hG c)⟩

/-- The notion agrees with the one used for the model structure on Δ-generated spaces. -/
theorem iff_serreFibrations {U V : DeltaGenerated} (q : U ⟶ V) :
    DeltaGenerated.serreFibrations q ↔ q.hom.hom.IsSerreFibration :=
  Iff.rfl

/-- The notion agrees with the one of the lemmas on that model structure. -/
theorem iff_deltaGeneratedQuillen (p : C(E, B)) :
    DeltaGeneratedQuillen.IsSerreFibration p ↔ p.IsSerreFibration :=
  Iff.rfl

end ContinuousMap.SerreFibrationSanity
