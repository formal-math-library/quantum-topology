import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Action
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.PuncturedPlane
import Canon.Other.Proofs.Manifold.Surface
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The genus of the standard surface

Homomorphisms to commutative groups can be prescribed on the loops around and across the holes of
the standard surface: the punctured plane gives the values around the holes, and composing with the
twist about one hole gives the values across it. As these loops generate, the first homology is
free on them, so the standard surface is the closed surface of genus `g`.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile

variable {g : ℕ}

/-- Homomorphisms to a commutative group take any values on the loops of the standard surface. -/
theorem exists_commHom {G : Type*} [CommGroup G] (X Y : ℕ → G) :
    ∃ f : FundamentalGroup (Surface g) (base g) →* G,
      ∀ k < g, f ((loops g).x k) = X k ∧ f ((loops g).s k) = Y k := by
  obtain ⟨F, hF⟩ := exists_planeHom (g := g) X
  let F' := F.comp (FundamentalGroup.mapOfEq (planeMap g) rfl)
  have hG : ∀ i < g, ∃ f : FundamentalGroup (Surface g) (base g) →* G,
      ∀ k < g, f ((loops g).x k) = 1 ∧ f ((loops g).s k) = if k = i then Y i else 1 :=
          fun i hi => by
    obtain ⟨W, hW⟩ := exists_planeHom (g := g) fun k => if k = i then Y i else 1
    let W' := W.comp (FundamentalGroup.mapOfEq (planeMap g) rfl)
    obtain ⟨φ, hb, -, hφ⟩ := exists_diffeomorph_twist (g := g) (τ := .handle i) hi
    refine ⟨W'.comp (loopAction φ hb) / W', fun k hk => ?_⟩
    have hx : W' ((loops g).x k) = if k = i then Y i else 1 := (hW k hk).1
    have hs : W' ((loops g).s k) = 1 := (hW k hk).2
    simp only [MonoidHom.div_apply, MonoidHom.comp_apply, (hφ k hk).1, (hφ k hk).2, Twist.self,
      Twist.act, Twist.center, div_self', true_and]
    split_ifs with h
    · subst h
      rw [map_mul, hs, show W' ((loops g).x k) = Y k by simpa using hx, one_mul, div_one]
    · rw [hs, div_one]
  choose! f hf using hG
  refine ⟨F' * ∏ i ∈ Finset.range g, f i, fun k hk => ?_⟩
  have h : ∀ a, (∏ i ∈ Finset.range g, f i) a = ∏ i ∈ Finset.range g, f i a :=
    fun a => MonoidHom.finsetProd_apply f _ a
  constructor
  · rw [MonoidHom.mul_apply, h, Finset.prod_eq_one fun i hi =>
      (hf i (Finset.mem_range.1 hi) k hk).1, mul_one]
    exact (hF k hk).1
  · rw [MonoidHom.mul_apply, h, Finset.prod_congr rfl fun i hi =>
      (hf i (Finset.mem_range.1 hi) k hk).2, Finset.prod_ite_eq (Finset.range g) k Y,
      if_pos (Finset.mem_range.2 hk)]
    exact mul_eq_right.2 (hF k hk).2

/-- Homomorphisms to a commutative group that agree on the loops are equal. -/
theorem commHom_ext {G : Type*} [CommGroup G]
    {f f' : FundamentalGroup (Surface g) (base g) →* G}
    (hx : ∀ k < g, f ((loops g).x k) = f' ((loops g).x k))
    (hs : ∀ k < g, f ((loops g).s k) = f' ((loops g).s k)) : f = f' := by
  refine MonoidHom.ext fun a => ?_
  obtain ⟨w, rfl⟩ := presentation_surjective a
  refine DFunLike.congr_fun (PresentedGroup.ext (φ := f.comp (presentation g))
    (ψ := f'.comp (presentation g)) fun ib => ?_) w
  have hv : presentation g (PresentedGroup.of ib) = (loops g).standard g ib := by
    unfold presentation Canon.CharacterVariety.HandlebodyDensity.representationOfTuple
    exact PresentedGroup.toGroup.of _
  obtain ⟨i, b⟩ := ib
  simp only [MonoidHom.comp_apply, hv, Tuple.standard, map_mul, map_inv]
  rw [mul_comm (f _), mul_comm (f' _), mul_assoc, mul_assoc]
  simp only [mul_inv_cancel, mul_one]
  split_ifs
  · exact hs _ i.2
  · exact hx _ i.2

/-- The first homology of the standard surface is free of rank twice the genus. -/
theorem nonempty_firstHomology (p : Surface g) :
    Nonempty (AbelianizedFundamentalGroup (Surface g) p ≃+ (Fin (2 * g) → ℤ)) := by
  have h := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath p (base g))
  let e : ℕ → Fin 2 → Multiplicative (Fin g × Fin 2 → ℤ) := fun k b =>
    Multiplicative.ofAdd fun ib => if (ib.1 : ℕ) = k ∧ ib.2 = b then 1 else 0
  obtain ⟨Φ, hΦ⟩ := exists_commHom (g := g) (fun k => e k 1) fun k => e k 0
  let v : Fin g × Fin 2 → Abelianization (FundamentalGroup (Surface g) (base g)) := fun ib =>
    Abelianization.of (if ib.2 = 0 then (loops g).s ib.1 else (loops g).x ib.1)
  let Ψ : Multiplicative (Fin g × Fin 2 → ℤ) →*
      Abelianization (FundamentalGroup (Surface g) (base g)) :=
    { toFun := fun w => ∏ ib, v ib ^ Multiplicative.toAdd w ib
      map_one' := by simp
      map_mul' := fun w w' => by simp [zpow_add, Finset.prod_mul_distrib] }
  have hΨe : ∀ k (hk : k < g) (b : Fin 2), Ψ (e k b) = v (⟨k, hk⟩, b) := fun k hk b => by
    show ∏ ib, v ib ^ (if (ib.1 : ℕ) = k ∧ ib.2 = b then (1 : ℤ) else 0) = _
    rw [Finset.prod_eq_single (⟨k, hk⟩, b) (fun ib _ hne => ?_) (by simp)]
    · simp
    · rw [if_neg fun hh => hne (Prod.ext (Fin.ext hh.1) hh.2), zpow_zero]
  have h₁ : Ψ.comp Φ = Abelianization.of := commHom_ext
    (fun k hk => by rw [MonoidHom.comp_apply, (hΦ k hk).1, hΨe k hk]; simp [v])
    (fun k hk => by rw [MonoidHom.comp_apply, (hΦ k hk).2, hΨe k hk]; simp [v])
  have h₂ : ∀ ib, Abelianization.lift Φ (v ib) =
      Multiplicative.ofAdd (Pi.single ib (1 : ℤ)) := fun ib => by
    obtain ⟨i, b⟩ := ib
    simp only [v, Abelianization.lift_apply_of]
    have hs : e i b = Multiplicative.ofAdd (Pi.single (i, b) (1 : ℤ)) := by
      refine congrArg Multiplicative.ofAdd (funext fun jc => ?_)
      rw [Pi.single_apply]
      exact if_congr ⟨fun hh => Prod.ext (Fin.ext hh.1) hh.2, fun hh => by simp [hh]⟩ rfl rfl
    fin_cases b
    · exact (hΦ i i.2).2.trans hs
    · exact (hΦ i i.2).1.trans hs
  let E : Abelianization (FundamentalGroup (Surface g) (base g)) ≃*
      Multiplicative (Fin g × Fin 2 → ℤ) :=
    MonoidHom.toMulEquiv (Abelianization.lift Φ) Ψ
      (Abelianization.hom_ext _ _ (MonoidHom.ext fun a => by
        simpa using DFunLike.congr_fun h₁ a))
      (MonoidHom.ext fun w => Multiplicative.toAdd.injective (funext fun ib => by
        simp [Ψ, h₂, toAdd_prod, Finset.sum_apply, Pi.single_apply]))
  exact ⟨((h.abelianizationCongr.trans E).toAdditive.trans
    (AddEquiv.additiveMultiplicative _)).trans
      (LinearEquiv.funCongrLeft ℤ ℤ
        ((finProdFinEquiv.trans (finCongr (mul_comm g 2))).symm)).toAddEquiv⟩

/-- The standard surface is the closed oriented surface of genus `g`. -/
theorem isSurfaceOfType (g : ℕ) : IsSurfaceOfType g 0 (Surface g) where
  orientable :=
    have : SecondCountableTopology (Surface g) :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (Surface g)
    isOrientableManifold_of_manifoldOrientation (StandardCollar.orientation g)
  compactSpace := inferInstance
  connectedSpace := inferInstance
  boundaryComponents := by
    have hb : manifoldBoundary 2 (Surface g) = ∅ :=
      manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace
    have : IsEmpty (manifoldBoundary 2 (Surface g)) := by
      rw [hb]
      infer_instance
    have : IsEmpty (ConnectedComponents (manifoldBoundary 2 (Surface g))) :=
      ⟨fun c => by obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe c; exact isEmptyElim y⟩
    exact ⟨Equiv.equivOfIsEmpty _ _⟩
  firstHomology := nonempty_firstHomology

end Canon.StandardSurface

end
