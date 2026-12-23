import Canon.Topology.VectorBundle.Classical.DoubleCover

open Bundle Finsupp

namespace Bundle.DoubleCoverLine.Sanity

/-- Characterisation: for any map `p : X → B` and two distinct points `x ≠ x'` of the fibre over
`b`, the class of `(x, t)` equals the class of `(x', -t)` in the fibre over `b`. -/
theorem mk_single_eq_mk_single_neg {X B : Type*} (p : X → B) {b : B} {x x' : p ⁻¹' {b}}
    (h : x ≠ x') (t : ℝ) :
    (Submodule.Quotient.mk (single x t) : DoubleCoverLine p b) =
      Submodule.Quotient.mk (single x' (-t)) := by
  rw [Submodule.Quotient.eq]
  have e : single x t - single x' (-t) = t • (single x 1 + single x' 1) := by
    rw [smul_add, smul_single_one, smul_single_one, single_neg, sub_neg_eq_add]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, x', h, rfl⟩)

/-- Non-degeneracy: if the fibre of `p` over `b` consists of exactly the two points `x ≠ x'`, the
classes of `(x, 1)` and `(x', 1)` in the fibre over `b` are different; in particular the fibre is
not `0`. -/
theorem mk_single_ne_mk_single {X B : Type*} (p : X → B) {b : B} {x x' : p ⁻¹' {b}}
    (h : x ≠ x') (hx : ∀ y, y = x ∨ y = x') :
    (Submodule.Quotient.mk (single x 1) : DoubleCoverLine p b) ≠
      Submodule.Quotient.mk (single x' 1) := by
  classical
  let φ : (p ⁻¹' {b} →₀ ℝ) →ₗ[ℝ] ℝ := lapply x - lapply x'
  have hφ : doubleCoverRelations p b ≤ LinearMap.ker φ := by
    rw [doubleCoverRelations, Submodule.span_le]
    rintro v ⟨y, z, hyz, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hx y with rfl | rfl <;> rcases hx z with rfl | rfl
    · exact absurd rfl hyz
    · simp [φ, h, h.symm]
    · simp [φ, h, h.symm]
    · exact absurd rfl hyz
  intro heq
  have := congrArg ((doubleCoverRelations p b).liftQ φ hφ) heq
  simp only [Submodule.liftQ_apply] at this
  simp [φ, h, h.symm] at this
  norm_num at this

/-- The trivial double cover `Bool → Unit` of a point. -/
def pointCover : Bool → Unit := fun _ => ()

/-- Characterisation: for the trivial double cover of a point, every vector in the fibre is the
class of `(true, t)` for some real `t`, i.e. the class map `X × ℝ → E` is onto the fibre. -/
theorem exists_mk_eq_pointCover (v : DoubleCoverLine pointCover ()) :
    ∃ t : ℝ, DoubleCoverLine.mk pointCover (true, t) = ⟨(), v⟩ := by
  classical
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  let xt : pointCover ⁻¹' {()} := ⟨true, rfl⟩
  let xf : pointCover ⁻¹' {()} := ⟨false, rfl⟩
  refine ⟨f xt - f xf, ?_⟩
  refine TotalSpace.mk_inj.2 ?_
  change (Submodule.Quotient.mk (single xt (f xt - f xf)) : DoubleCoverLine pointCover ()) =
    Submodule.Quotient.mk f
  rw [Submodule.Quotient.eq]
  have hne : xt ≠ xf := fun e => absurd (congrArg Subtype.val e) (by decide)
  have e : single xt (f xt - f xf) - f = (-f xf) • (single xt 1 + single xf 1) := by
    ext y
    obtain rfl | rfl : y = xt ∨ y = xf := by
      obtain ⟨a, ha⟩ := y
      cases a
      · exact Or.inr rfl
      · exact Or.inl rfl
    · simp [hne]
    · simp [hne.symm]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨xt, xf, hne, rfl⟩)

/-- Characterisation: the total space carries the quotient topology of `X × ℝ`, so the class
map `X × ℝ → E` is continuous, and the projection `E → B` is continuous when `p` is. -/
theorem continuous_mk_and_proj {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (p : X → B) (hp : Continuous p) :
    Continuous (DoubleCoverLine.mk p) ∧
      Continuous (TotalSpace.proj : TotalSpace ℝ (DoubleCoverLine p) → B) :=
  ⟨continuous_coinduced_rng, continuous_coinduced_dom.2 (hp.comp continuous_fst)⟩

end Bundle.DoubleCoverLine.Sanity
