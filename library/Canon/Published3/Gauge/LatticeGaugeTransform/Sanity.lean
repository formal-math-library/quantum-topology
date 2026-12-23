import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Canon.Published3.Gauge.LatticeGaugeTransform

/-!
# Tests for lattice gauge transformations

* They form a right action, and respect the reversal of links.
* The product of the values of the field along a path changes at the two ends alone.
* A field on a line can be made trivial; the fields on a loop are classified by conjugacy classes.
-/

namespace Published3.LatticeGaugeTransformSanity

variable {V L G : Type*} [Group G] (s t : L → V)

/-- The trivial gauge transformation. -/
theorem transform_one (U : L → G) : latticeGaugeTransform s t 1 U = U := by
  ext i
  simp [latticeGaugeTransform]

/-- The gauge transformations act from the right. -/
theorem transform_mul (h k : V → G) (U : L → G) :
    latticeGaugeTransform s t (h * k) U =
      latticeGaugeTransform s t k (latticeGaugeTransform s t h U) := by
  ext i
  simp [latticeGaugeTransform, mul_assoc]

/-- If the field has inverse values on a link and on the reversed link, then so has the transformed
field. -/
theorem transform_reverse {r : L → L} (hr : ∀ i, s (r i) = t i) (hr' : ∀ i, t (r i) = s i)
    (h : V → G)
    {U : L → G} (hU : ∀ i, U (r i) = (U i)⁻¹) (i : L) :
    latticeGaugeTransform s t h U (r i) = (latticeGaugeTransform s t h U i)⁻¹ := by
  simp [latticeGaugeTransform, hr, hr', hU, mul_assoc]

/-- The parallel transport along a path changes at its two ends alone. -/
theorem prod_transform (h : V → G) (U : L → G) (i : L) (l : List L)
    (hl : (i :: l).IsChain fun i j => t i = s j) :
    ((i :: l).map (latticeGaugeTransform s t h U)).prod =
      (h (s i))⁻¹ * ((i :: l).map U).prod * h (t ((i :: l).getLast (List.cons_ne_nil i l))) := by
  induction l generalizing i with
  | nil => simp [latticeGaugeTransform]
  | cons j l ih =>
    rw [List.isChain_cons_cons] at hl
    have e : ((i :: j :: l).map U).prod = U i * ((j :: l).map U).prod := by
      rw [List.map_cons, List.prod_cons]
    rw [List.map_cons, List.prod_cons, ih j hl.2, e, List.getLast_cons (List.cons_ne_nil j l),
      latticeGaugeTransform, hl.1]
    group

/-- Every field on a line is gauge equivalent to the trivial field. -/
theorem exists_transform_line (U : ℕ → G) :
    ∃ h : ℕ → G, latticeGaugeTransform (fun i => i) (fun i => i + 1) h U = 1 := by
  refine ⟨fun n => (((List.range n).map U).prod)⁻¹, ?_⟩
  ext i
  simp [latticeGaugeTransform, List.range_succ]

/-- On a single loop two fields are gauge equivalent if and only if their values are conjugate. -/
theorem exists_transform_loop_iff (U U' : Unit → G) :
    (∃ h : Unit → G, latticeGaugeTransform (fun _ => ()) (fun _ => ()) h U = U') ↔
      IsConj (U ()) (U' ()) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨(h ())⁻¹, by simp [latticeGaugeTransform]⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun _ => c⁻¹, ?_⟩
    ext
    simpa [latticeGaugeTransform] using hc

/-- The formula for the graphs of the combinatorial quantisation of Chern–Simons theory. -/
theorem eq_linkGraph_gaugeTransform (Γ : LinkGraph V L) (h : V → G) (U : L → G) :
    latticeGaugeTransform Γ.source Γ.target h U = Γ.gaugeTransform h U :=
  rfl

end Published3.LatticeGaugeTransformSanity
