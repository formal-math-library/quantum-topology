import Canon.Lemmas.SmallIndexSubfactors.FixedPoints.Index
import Canon.Subfactor.SmallIndex.Proofs.GroupModel.GroupTower
import Canon.Lemmas.Subfactor.TowerRelativeCommutantIso
import Canon.Subfactor.StandardInvariant

/-!
# The standard invariant of a group–subgroup subfactor from a tower with a group action

Let a finite group `G` act outerly on a factor `R` of type II₁ and let `Q` be the fixed points
of the stabiliser of a point of a finite transitive `G`-set `X`, `P` those of `G`. If `G` acts
compatibly on an algebraic Jones tower `ℂ ⊆ ℂ^X ⊆ ⋯`, the fixed points of the amplified tower
form a Jones tower of `P ≤ Q`. So, whichever standard invariant of `P ≤ Q` is taken, its box
`(0, k)` is the algebra of fixed points of the level `k`, and its box `(1, k)` the algebra of
those that commute with the points.

## Main results

* `SmallIndexSubfactors.exists_subgroupCoordinates`
* `SmallIndexSubfactors.isJonesTower_groupLevel`
* `SmallIndexSubfactors.nonempty_algEquiv_alg_zero`,
  `SmallIndexSubfactors.nonempty_algEquiv_alg_one`
-/

open scoped TensorProduct
open Subfactor Subfactor.JonesAmplification

universe u v w x y z

namespace SmallIndexSubfactors

/-- A box of a standard invariant is isomorphic to any algebra that maps injectively onto the
relative commutant with the same indices in some Jones tower of the inclusion. -/
theorem nonempty_algEquiv_alg_of_range {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H} {𝔄 : Type w} [Ring 𝔄]
    [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {Γ : CommutingSquareLattice 𝔄}
    (hΓ : IsStandardInvariant N M Γ) {B : Type y} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (hT : IsJonesTower N M T e tr) {i k : ℕ} {C : Type z} [Ring C] [Algebra ℂ C]
    (L : C →ₐ[ℂ] B) (hL : Function.Injective L)
    (hrange : ∀ b, b ∈ relativeCommutant (T i) (T k) ↔ ∃ c, L c = b) :
    Nonempty (Γ.alg i k ≃ₐ[ℂ] C) := by
  obtain ⟨-, B₀, _, _, _, _, T₀, e₀, tr₀, hT₀, φ, hφ, -⟩ := hΓ
  obtain ⟨Ψ, hΨ, -⟩ := hT₀.exists_starAlgEquiv_iSup_relativeCommutant hT
  let f : Γ.alg i k →ₐ[ℂ] B :=
    (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B).subtype.toAlgHom.comp
      ((φ.trans Ψ).toAlgEquiv.toAlgHom.comp (Γ.alg i k).subtype.toAlgHom)
  have hval : ∀ a : Γ.alg i k, f a = (Ψ (φ a) : B) := fun _ => rfl
  have hf : Function.Injective f := fun a a' h =>
    Subtype.ext ((φ.trans Ψ).injective (Subtype.ext h))
  have hrange' : f.range = L.range := by
    refine SetLike.ext fun b => ⟨?_, fun hb => ?_⟩
    · rintro ⟨a, rfl⟩
      exact (hrange _).1 ((hΨ i k _).2 ((hφ i k a).1 a.2))
    · obtain ⟨c, rfl⟩ := hb
      have hc : L c ∈ relativeCommutant (T i) (T k) := (hrange _).2 ⟨c, rfl⟩
      have hc0 : L c ∈ (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) :=
        le_iSup (fun j => relativeCommutant (T 0) (T j)) k <|
          Tower.mem_relativeCommutant_of_le
            (monotone_nat_of_le_succ hT.isAlgebraic.mono (Nat.zero_le i)) le_rfl hc
      obtain ⟨a, ha⟩ := (φ.trans Ψ).surjective ⟨L c, hc0⟩
      have hb : L c = (Ψ (φ a) : B) := (congrArg Subtype.val ha).symm
      exact ⟨⟨a, (hφ i k a).2 ((hΨ i k _).1 (hb ▸ hc))⟩, hb.symm⟩
  exact ⟨(AlgEquiv.ofInjective f hf).trans
    ((Subalgebra.equivOfEq _ _ hrange').trans (AlgEquiv.ofInjective L hL).symm)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R P Q : VonNeumannAlgebra H} {G : Type v} [Group G] [Finite G]
  {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)}

/-- For an outer action of a finite group there are finitely many pairs of fixed points
`(p j, q j)` of a subgroup with `∑ j, α h (p j) * q j` equal to `1` on the subgroup and to `0`
elsewhere. -/
theorem exists_subgroupCoordinates (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    (S : Subgroup G) :
    ∃ (m : ℕ) (p q : Fin m → R.toStarSubalgebra),
      (∀ j, ∀ h ∈ S, α h (p j) = p j) ∧ (∀ j, ∀ h ∈ S, α h (q j) = q j) ∧
      (∀ h ∈ S, ∑ j, α h (p j) * q j = 1) ∧ ∀ h ∉ S, ∑ j, α h (p j) * q j = 0 := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨m, u, v, huv⟩ := exists_groupCoordinates hα hR
  refine ⟨m, fun j => ∑ t : S, α t (v j),
    fun j => (Fintype.card S : ℂ)⁻¹ • ∑ t : S, α t (u j),
    fun j => action_sum_subgroup S (v j),
    fun j h hh => by simp only [map_smul, action_sum_subgroup S (u j) h hh], ?_⟩
  have key : ∀ h, (∑ j, α h (∑ t : S, α t (v j)) *
        (Fintype.card S : ℂ)⁻¹ • ∑ t : S, α t (u j)) =
      (Fintype.card S : ℂ)⁻¹ • ∑ t : S, ∑ t' : S, if (t' : G) = h * t then 1 else 0 := by
    intro h
    have e : ∀ (j : Fin m) (t t' : S), α h (α t (v j)) * α t' (u j) =
        α t' (α ((t' : G)⁻¹ * (h * t)) (v j) * u j) := fun j t t' => by
      rw [map_mul (α (t' : G)), ← action_mul_apply, ← action_mul_apply, mul_inv_cancel_left]
    simp only [mul_smul_comm, ← Finset.smul_sum, map_sum, Finset.sum_mul, Finset.mul_sum, e]
    congr 1
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [← map_sum, huv]
    simp only [inv_mul_eq_one, apply_ite (α _), map_one, map_zero]
  refine ⟨fun h hh => ?_, fun h hh => ?_⟩
  · rw [key]
    have e : ∀ t : S, (∑ t' : S, if (t' : G) = h * t then (1 : R.toStarSubalgebra) else 0) = 1 :=
      fun t => by
        rw [Finset.sum_eq_single ⟨h * t, S.mul_mem hh t.2⟩
          (fun t' _ ht => if_neg fun e' => ht (Subtype.ext e'))
          (fun hn => absurd (Finset.mem_univ _) hn), if_pos rfl]
    rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  · rw [key, Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun t' _ => if_neg fun e =>
      hh (by simpa [e] using S.mul_mem t'.2 (S.inv_mem t.2)), smul_zero]

variable {X : Type*} [Fintype X] [DecidableEq X] [MulAction G X] {B : Type*} [Ring B]
  [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {A : ℕ → StarSubalgebra ℂ B} {ea : ℕ → B}
  {tr : B →ₗ[ℂ] ℂ} {ρ : G →* (B ≃⋆ₐ[ℂ] B)} {d : X → B} {x₀ : X}
  (hα : IsOuterAction R α) (hR : R.IsIIOneFactor) (hP : IsFixedPointAlgebra R α Set.univ P)
  (hQ : IsFixedPointAlgebra R α (MulAction.stabilizer G x₀ : Set G) Q)
  (hx₀ : ∀ y : X, ∃ g : G, g • x₀ = y)
  (hA : IsAlgebraicJonesTower A ea tr)
  (hpos : ∀ φ : R.toStarSubalgebra →ₗ[ℂ] ℂ, φ 1 = 1 →
    (∀ a, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r) →
    ∀ k, ∀ y ∈ ampLevel R.toStarSubalgebra (A k), y ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ ampTr tr φ (star y * y) = r)
  (hρA : ∀ h k, ∀ y ∈ A k, ρ h y ∈ A k) (hρe : ∀ h k, ρ h (ea k) = ea k)
  (hρtr : ∀ h y, tr (ρ h y) = tr y) (hρd : ∀ h y, ρ h (d y) = d (h • y))
  (hA0 : A 0 = ⊥) (hd1 : ∀ y, d y ∈ A 1) (hA1 : ∀ z ∈ A 1, ∃ c : X → ℂ, z = ∑ y, c y • d y)
  (hdd : ∀ y y', d y * d y' = if y = y' then d y else 0) (hd0 : ∀ y, d y ≠ 0)
  (hdsum : ∑ y, d y = 1) (hdstar : ∀ y, star (d y) = d y)
  (hde : (Fintype.card X : ℂ) • ∑ y, d y * ea 1 * d y = 1)

include hα hR hP hQ hx₀ hA hpos hρA hρe hρtr hρd hA0 hd1 hA1 hdd hd0 hdsum hdstar hde in
/-- **The fixed points of the amplified tower form a Jones tower** of the inclusion of the fixed
points of the group in those of the stabiliser. -/
theorem isJonesTower_groupLevel :
    ∃ t : B ⊗[ℂ] R.toStarSubalgebra →ₗ[ℂ] ℂ,
      IsJonesTower P Q (groupLevel A ρ α) (fun k => ea k ⊗ₜ[ℂ] (1 : R.toStarSubalgebra)) t := by
  obtain ⟨τ, hτ⟩ := hR.2.2
  choose g hg using hx₀
  obtain ⟨m, p, q, hp, hq, hin, hout⟩ :=
    exists_subgroupCoordinates hα hR (MulAction.stabilizer G x₀)
  have hφα : ∀ h a, traceFunctional hτ (α h a) = traceFunctional hτ a := fun h a =>
    hτ.apply_starAlgEquiv hR.1 hτ (α h) a
  have hT := isAlgebraicJonesTower_groupTower (α := α) hg hA (traceFunctional_one hτ)
    (traceFunctional_mul_comm hτ) hφα
    (hpos _ (traceFunctional_one hτ) fun a ha => exists_pos_traceFunctional hτ a ha)
    hρA hρe hρtr hρd hd1 hde hp hq hin hout
  obtain ⟨hPf, hQf, ⟨hPQ, -⟩, hidx⟩ :=
    isIrreducible_and_jonesIndex_of_isFixedPointAlgebra hα hR hP hQ
  obtain ⟨E, hE⟩ :=
    exists_orbitEquiv (α := α) hg hρd hd1 hA1 hdd hd0 hdsum hdstar
  let K : StarSubalgebra ℂ R.toStarSubalgebra :=
    fixedPoints (α.comp (MulAction.stabilizer G x₀).subtype)
  let j : Q.toStarSubalgebra →⋆ₐ[ℂ] R.toStarSubalgebra :=
    StarSubalgebra.inclusion (S₁ := Q.toStarSubalgebra) (S₂ := R.toStarSubalgebra) hQ.1
  have hj : ∀ y, j y ∈ K := fun y s => (hQ.2 (j y)).1 y.2 s s.2
  have hbij : Function.Bijective (j.codRestrict K hj) := by
    refine ⟨fun y y' e => Subtype.ext
      (congrArg (fun r : K => ((r : R.toStarSubalgebra) : H →L[ℂ] H)) e), fun r => ?_⟩
    exact ⟨⟨(r : R.toStarSubalgebra), (hQ.2 r.1).2 fun s hs => r.2 ⟨s, hs⟩⟩, rfl⟩
  refine ⟨_, isJonesTower_of_isAlgebraicJonesTower hPf hQf hPQ
    (by rw [hidx]; exact ENNReal.natCast_ne_top _) hT
    ⟨(StarAlgEquiv.ofBijective _ hbij).trans E, fun y => ?_, fun σ hσ y => ?_⟩⟩
  · rw [StarAlgEquiv.trans_apply, hE]
    refine (orbitLift_mem_level_zero_iff hg hρd hA0 hdd hd0 hdsum
      fun s hs => (hQ.2 (j y)).1 y.2 s hs).trans ?_
    exact ⟨fun h => (hP.2 (j y)).2 fun h' _ => h h', fun h h' => (hP.2 (j y)).1 h h' trivial⟩
  · rw [StarAlgEquiv.trans_apply, hE]
    simp only [orbitLift, map_sum, ampTr_tmul, hφα, ← Finset.sum_mul]
    rw [← map_sum, hdsum, hA.tr_one, one_mul]
    exact ((hτ.of_le hQ.1).eq_of_isFactor hQf.1 hσ y.2).symm

variable {𝔄 : Type w} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {Γ : CommutingSquareLattice 𝔄} {C : Type*} [Ring C] [Algebra ℂ C] {k : ℕ}

include hα hR hP hQ hx₀ hA hpos hρA hρe hρtr hρd hA0 hd1 hA1 hdd hd0 hdsum hdstar hde in
/-- **The boxes `(0, k)`** of the standard invariant are the fixed points of the levels. -/
theorem nonempty_algEquiv_alg_zero (hΓ : IsStandardInvariant P Q Γ) (L : C →ₐ[ℂ] B)
    (hL : Function.Injective L)
    (hrange : ∀ z, (z ∈ A k ∧ ∀ h, ρ h z = z) ↔ ∃ c, L c = z) :
    Nonempty (Γ.alg 0 k ≃ₐ[ℂ] C) := by
  obtain ⟨t, hJ⟩ := isJonesTower_groupLevel hα hR hP hQ hx₀ hA hpos hρA hρe hρtr hρd hA0 hd1 hA1
    hdd hd0 hdsum hdstar hde
  obtain ⟨τ, hτ⟩ := hR.2.2
  refine nonempty_algEquiv_alg_of_range hΓ hJ (Algebra.TensorProduct.includeLeft.comp L)
    ((tmul_one_injective (traceFunctional_one hτ)).comp hL) fun b => ?_
  rw [mem_relativeCommutant_groupLevel_zero (traceFunctional_one hτ) hA0
    (fun a ha => eq_smul_one_of_forall_fixed_comm hα hR a ha) k]
  refine ⟨fun ⟨z, hz, hfix, e⟩ => ?_, fun ⟨c, hc⟩ => ⟨L c, ((hrange _).2 ⟨c, rfl⟩).1,
    ((hrange _).2 ⟨c, rfl⟩).2, hc.symm⟩⟩
  obtain ⟨c, rfl⟩ := (hrange z).1 ⟨hz, hfix⟩
  exact ⟨c, e.symm⟩

include hα hR hP hQ hx₀ hA hpos hρA hρe hρtr hρd hA0 hd1 hA1 hdd hd0 hdsum hdstar hde in
/-- **The boxes `(1, k)`** of the standard invariant are the fixed points of the levels that
commute with the points. -/
theorem nonempty_algEquiv_alg_one (hΓ : IsStandardInvariant P Q Γ) (L : C →ₐ[ℂ] B)
    (hL : Function.Injective L)
    (hrange : ∀ z, (z ∈ A k ∧ (∀ h, ρ h z = z) ∧ ∀ y, d y * z = z * d y) ↔ ∃ c, L c = z) :
    Nonempty (Γ.alg 1 k ≃ₐ[ℂ] C) := by
  obtain ⟨t, hJ⟩ := isJonesTower_groupLevel hα hR hP hQ hx₀ hA hpos hρA hρe hρtr hρd hA0 hd1 hA1
    hdd hd0 hdsum hdstar hde
  obtain ⟨τ, hτ⟩ := hR.2.2
  choose g hg using hx₀
  obtain ⟨m, p, q, hp, hq, hin, hout⟩ :=
    exists_subgroupCoordinates hα hR (MulAction.stabilizer G x₀)
  refine nonempty_algEquiv_alg_of_range hΓ hJ (Algebra.TensorProduct.includeLeft.comp L)
    ((tmul_one_injective (traceFunctional_one hτ)).comp hL) fun b => ?_
  rw [mem_relativeCommutant_groupLevel_one hg (traceFunctional_one hτ) hρd hA0 hd1 hA1 hp hin hout
    (fun a ha => eq_smul_one_of_forall_fixed_comm hα hR a ha) (hA.mono 0) k]
  refine ⟨fun ⟨z, hz, hfix, hzd, e⟩ => ?_, fun ⟨c, hc⟩ => ⟨L c, ((hrange _).2 ⟨c, rfl⟩).1,
    ((hrange _).2 ⟨c, rfl⟩).2.1, ((hrange _).2 ⟨c, rfl⟩).2.2, hc.symm⟩⟩
  obtain ⟨c, rfl⟩ := (hrange z).1 ⟨hz, hfix, hzd⟩
  exact ⟨c, e.symm⟩

end SmallIndexSubfactors
