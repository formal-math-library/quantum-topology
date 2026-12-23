/-
Tests for the homomorphisms of topologically free modules.
-/
import Canon.Published3.Hadic.ModuleHom
import Canon.Hadic.Module.Sanity

/-!
# Tests for `Published3.moduleHoms`

The homomorphisms are the linear maps of the morphisms of the category of topologically free
modules; they contain the identities and are closed under composition.  Over `k⟦X⟧` itself every
linear map is a homomorphism; over the formal series with coefficients in `ℚ × ℚ` the exchange of
the two coordinates of the regular module is not one.  A homomorphism from the regular module is
determined by its value at `1`.
-/

namespace Published3.ModuleHomSanity

universe u v

open CategoryTheory PowerSeries Hadic FormalHom ModuleSanity

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]

/-- The homomorphisms are the linear maps given by the morphisms of the category of topologically
free modules, and each is given by exactly one of them. -/
theorem mem_moduleHoms_iff (M N : TopologicallyFreeModule k A)
    (f : Series M.V →ₗ[k⟦X⟧] Series N.V) :
    f ∈ moduleHoms M N ↔ ∃! g : M ⟶ N, homLinearMap g = f := by
  refine ⟨fun h => existsUnique_homLinearMap_eq f fun a => LinearMap.ext fun v => h a v, ?_⟩
  rintro ⟨g, rfl, -⟩ a v
  exact LinearMap.congr_fun (homLinearMap_comp_actionHom g a) v

/-- The identity is a homomorphism. -/
theorem id_mem_moduleHoms (M : TopologicallyFreeModule k A) : LinearMap.id ∈ moduleHoms M M :=
  fun _ _ => rfl

/-- A composite of homomorphisms is a homomorphism. -/
theorem comp_mem_moduleHoms {M N P : TopologicallyFreeModule k A}
    {f : Series M.V →ₗ[k⟦X⟧] Series N.V} {g : Series N.V →ₗ[k⟦X⟧] Series P.V}
    (hf : f ∈ moduleHoms M N) (hg : g ∈ moduleHoms N P) : g ∘ₗ f ∈ moduleHoms M P := fun a v => by
  rw [LinearMap.comp_apply, hf a v, hg a (f v), LinearMap.comp_apply]

/-- Over the algebra `k⟦X⟧` itself every linear map is a homomorphism. -/
theorem moduleHoms_scalar (M N : TopologicallyFreeModule k k⟦X⟧) : moduleHoms M N = ⊤ := by
  refine eq_top_iff.2 fun f _ a v => ?_
  rw [ρ_self, ρ_self, AlgEquiv.commutes, AlgEquiv.commutes, Module.algebraMap_end_apply,
    Module.algebraMap_end_apply, map_smul]

/-- In the regular module of the formal series over `S` a series acts by the Cauchy product. -/
theorem coeff_regular (S : Type u) [Ring S] [Algebra k S] [Module.Free k S]
    (a : FormalSeries S) (v : Series S) (n : ℕ) :
    (Series.endAlgEquiv ((regular (k := k) S).ρ a) v).coeff n =
      ∑ p ∈ Finset.antidiagonal n, coeff p.1 (FormalSeries.toPowerSeries a) * v.coeff p.2 :=
  (coeff_actionHom (regular (k := k) S) a v n).trans
    (Finset.sum_congr rfl fun p _ => coeff_regular_ρ S a p.1 (v.coeff p.2))

/-- The exchange of the two coordinates of the formal series with coefficients in `ℚ × ℚ`. -/
noncomputable def swapSeries : Series (ℚ × ℚ) →ₗ[ℚ⟦X⟧] Series (ℚ × ℚ) :=
  Series.ofHom (FormalHom.const ((LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ)))

theorem coeff_swapSeries (v : Series (ℚ × ℚ)) (n : ℕ) :
    (swapSeries v).coeff n = (v.coeff n).swap := by
  rw [swapSeries, Series.coeff_ofHom, applySeries_const]
  rfl

/-- The exchange of the two coordinates is not a homomorphism of the regular module of the formal
series with coefficients in `ℚ × ℚ`. -/
theorem swapSeries_notMem :
    swapSeries ∉ moduleHoms (regular (k := ℚ) (ℚ × ℚ)) (regular (k := ℚ) (ℚ × ℚ)) := by
  intro h
  let a : FormalSeries (ℚ × ℚ) := FormalSeries.toPowerSeries.symm (C (1, 0))
  let v : Series (ℚ × ℚ) := Series.mk (Pi.single 0 (1, 0))
  have h1 := (coeff_swapSeries _ 0).symm.trans (congrArg (fun w => Series.coeff w 0) (h a v))
  have h2 := ((congrArg Prod.swap (coeff_regular (k := ℚ) (ℚ × ℚ) a v 0)).symm.trans h1).trans
    (coeff_regular (k := ℚ) (ℚ × ℚ) a (swapSeries v) 0)
  simp [a, v, coeff_swapSeries] at h2

/-- A homomorphism from the regular module is determined by its value at `1`. -/
theorem eq_of_apply_one {S : Type u} [Ring S] [Algebra k S] [Module.Free k S]
    {N : TopologicallyFreeModule k (FormalSeries S)} {f g : Series S →ₗ[k⟦X⟧] Series N.V}
    (hf : f ∈ moduleHoms (regular S) N) (hg : g ∈ moduleHoms (regular S) N)
    (h : f (Series.mk (Pi.single 0 (1 : S))) = g (Series.mk (Pi.single 0 (1 : S)))) : f = g := by
  refine LinearMap.ext fun v => ?_
  have key : Series.endAlgEquiv ((regular (k := k) S).ρ
      (FormalSeries.toPowerSeries.symm (PowerSeries.mk v.coeff)))
        (Series.mk (Pi.single 0 (1 : S))) = v := by
    refine Series.ext (funext fun n => (coeff_regular S _ _ n).trans ?_)
    change ∑ p ∈ Finset.antidiagonal n, coeff p.1 (PowerSeries.mk v.coeff) *
      (Pi.single 0 (1 : S) : ℕ → S) p.2 = v.coeff n
    rw [Finset.sum_eq_single (n, 0)]
    · simp
    · intro p hp hn
      have h0 : p.2 ≠ 0 := fun h0 => hn (Prod.ext (by
        have := Finset.mem_antidiagonal.1 hp
        omega) h0)
      simp [h0]
    · simp
  exact (congrArg f key).symm.trans (((hf _ _).trans ((congrArg _ h).trans (hg _ _).symm)).trans
    (congrArg g key))

end Published3.ModuleHomSanity
