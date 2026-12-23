import Canon.GroupTheory.LowerCentralQuotient
import Canon.Lemmas.FundamentalGroup.HomeomorphAut
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Surface.MappingClassGroup

/-!
# The Johnson filtration of a mapping class group

Let `π` be the fundamental group of a surface.  The `k`-th term of the Johnson filtration consists
of the mapping classes that act trivially on the nilpotent quotient `π ⧸ Γ_{k+1} π`; for a surface
with boundary and a base point there the action is by automorphisms, for a closed surface by outer
automorphisms.

## Main definitions

* `Surface.johnsonFiltration o x₀ hx₀ k`: the term `M(k)` for a base point on the boundary.
* `Surface.outerJohnsonFiltration o x₀ k`: the term `M(k)` read in outer automorphisms.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- The `k`-th term `M(k)` of the **Johnson filtration** of the mapping class group of a surface
with a base point `x₀` on its boundary: the mapping classes of the diffeomorphisms `f` for which
`f_*` is the identity of `π ⧸ Γ_{k+1} π`, where `π = π₁(S, x₀)` and `Γ₁ π = π`.

See more: mss-torelli-group-johnson p.7
See more: mss-torelli-group-johnson p.2
Convention: Γ_{k+1} is Mathlib's lower central series of index k, so k = 0 gives the whole group and, for a connected surface, k = 1 the Torelli group; one representative is asked, every other inducing the same map, as isotopies fix the base point. -/
def johnsonFiltration (x₀ : S) (hx₀ : x₀ ∈ I.boundary S) (k : ℕ) :
    Subgroup (Mod o (∅ : Set S)) where
  carrier := {φ | ∃ f : diffeoGroup o (∅ : Set S), QuotientGroup.mk f = φ ∧
    (QuotientGroup.map _ _ (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀))
        (Group.lowerCentralSeries_le_comap _ k)) = MonoidHom.id _}
  one_mem' := ⟨1, rfl, by
    ext y
    exact congrArg QuotientGroup.mk
      ((FundamentalGroup.mapOfEq_rfl_apply _ y).trans (FundamentalGroup.map_id_apply x₀ y))⟩
  mul_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    refine ⟨f * g, rfl, ?_⟩
    ext y
    have h := DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp ((g : S ≃ₜ S) : C(S, S))
      ((f : S ≃ₜ S) : C(S, S)) (g.2.1.2 x₀ hx₀) (f.2.1.2 x₀ hx₀) ((f * g).2.1.2 x₀ hx₀)) y
    exact (congrArg QuotientGroup.mk h.symm).trans
      ((DFunLike.congr_fun hf (QuotientGroup.mk _)).trans
        (DFunLike.congr_fun hg (QuotientGroup.mk y)))
  inv_mem' := by
    rintro _ ⟨f, rfl, hf⟩
    refine ⟨f⁻¹, rfl, ?_⟩
    ext y
    have h := DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp ((f⁻¹).1 : C(S, S))
      ((f : S ≃ₜ S) : C(S, S)) ((f⁻¹).2.1.2 x₀ hx₀) (f.2.1.2 x₀ hx₀)
      (Homeomorph.apply_symm_apply (f : S ≃ₜ S) x₀)) y
    have h' : ((f : S ≃ₜ S) : C(S, S)).comp ((f⁻¹).1 : C(S, S)) = ContinuousMap.id S :=
      ContinuousMap.ext (Homeomorph.apply_symm_apply (f : S ≃ₜ S))
    simp only [h'] at h
    exact ((DFunLike.congr_fun hf (QuotientGroup.mk _)).symm.trans
      (congrArg QuotientGroup.mk h)).trans
      (congrArg QuotientGroup.mk
        ((FundamentalGroup.mapOfEq_rfl_apply _ y).trans (FundamentalGroup.map_id_apply x₀ y)))

/-- The `k`-th term `M(k)` of the **Johnson filtration read in outer automorphisms**: the mapping
classes of the diffeomorphisms `f` for which, along some path from `f x₀` to `x₀`, the
automorphism induced by `f` is the identity of `π ⧸ Γ_{k+1} π`.  For a connected surface this is
the kernel of the homomorphism to `Out(π ⧸ Γ_{k+1} π)`, another path changing the automorphism
by an inner one.

See more: mss-torelli-group-johnson p.2
Convention: Γ_{k+1} is Mathlib's lower central series of index k, so k = 0 gives the whole group of a connected surface and k = 1 the Torelli group; one representative and one path are asked; used for closed surfaces, where the base point may move. -/
def outerJohnsonFiltration (x₀ : S) (k : ℕ) : Subgroup (Mod o (∅ : Set S)) where
  carrier := {φ | ∃ (f : diffeoGroup o (∅ : Set S)) (γ : Path ((f : S ≃ₜ S) x₀) x₀),
    QuotientGroup.mk f = φ ∧
      (QuotientGroup.map _ _ ((f : S ≃ₜ S).mulAutFundamentalGroup γ).toMonoidHom
          (Group.lowerCentralSeries_le_comap _ k)) = MonoidHom.id _}
  one_mem' := ⟨1, Path.refl x₀, rfl, by
    ext y
    refine congrArg QuotientGroup.mk ?_
    obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
    obtain rfl : FundamentalGroup.Concat.mk a = y := by rw [FundamentalGroup.Concat.mk, ha]; rfl
    refine (Homeomorph.mulAutFundamentalGroup_concatMk _ _ a).trans
      (Homeomorph.concatMk_eq_concatMk ?_)
    have ha' : a.map (1 : S ≃ₜ S).continuous = a := Path.ext rfl
    change Path.Homotopic.Quotient.mk ((Path.refl x₀).symm.trans
      ((a.map (1 : S ≃ₜ S).continuous).trans (Path.refl x₀))) = _
    rw [ha']
    simp⟩
  mul_mem' := by
    rintro _ _ ⟨f, γ, rfl, hf⟩ ⟨g, δ, rfl, hg⟩
    refine ⟨f * g, (δ.map (f : S ≃ₜ S).continuous).trans γ, rfl, ?_⟩
    ext y
    exact (congrArg QuotientGroup.mk (MulEquiv.congr_fun
      (Homeomorph.mulAutFundamentalGroup_comp (f : S ≃ₜ S) (g : S ≃ₜ S) γ δ) y)).trans
      ((DFunLike.congr_fun hf (QuotientGroup.mk _)).trans
        (DFunLike.congr_fun hg (QuotientGroup.mk y)))
  inv_mem' := by
    rintro _ ⟨f, γ, rfl, hf⟩
    refine ⟨f⁻¹, ((γ.map (f⁻¹).1.continuous).cast
      (Homeomorph.symm_apply_apply (f : S ≃ₜ S) x₀).symm rfl).symm, rfl, ?_⟩
    ext y
    refine (DFunLike.congr_fun hf (QuotientGroup.mk _)).symm.trans (congrArg QuotientGroup.mk ?_)
    obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
    obtain rfl : FundamentalGroup.Concat.mk a = y := by rw [FundamentalGroup.Concat.mk, ha]; rfl
    refine ((congrArg _ (Homeomorph.mulAutFundamentalGroup_concatMk _ _ a)).trans
      (Homeomorph.mulAutFundamentalGroup_concatMk _ _ _)).trans
      (Homeomorph.concatMk_eq_concatMk ?_)
    have hX : ∀ g : S ≃ₜ S, g = (f : S ≃ₜ S).symm → ∀ δ : Path (g x₀) x₀,
        (∀ t, δ t = g (γ (unitInterval.symm t))) →
        (δ.symm.trans ((a.map g.continuous).trans δ)).map (f : S ≃ₜ S).continuous =
          γ.trans (a.trans γ.symm) := by
      rintro g rfl δ hδ
      ext t
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs <;> simp [hδ]
    rw [hX (f⁻¹).1 rfl _ fun t => rfl]
    simp [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      ← Path.Homotopic.Quotient.trans_assoc (γ₀ := (Path.Homotopic.Quotient.mk γ).symm)]

end Surface
