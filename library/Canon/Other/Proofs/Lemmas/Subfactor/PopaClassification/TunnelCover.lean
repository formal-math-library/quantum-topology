import Canon.Other.Proofs.Lemmas.Subfactor.AmenableExtremal
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.FolnerLevel
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TowerReflection
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelFrame
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelTower
import Canon.Other.Proofs.Lemmas.Subfactor.TowerUnion

/-!
# Coverings by the projections of a Følner set

In the tunnel of a strongly amenable subfactor the minimal projections `p k` of a relative
commutant `S n′ ∩ S (i + 1)` that belong to a Følner set `K` of the principal graph lie in the
ideal of `e i` in `S n′ ∩ S i`. So `S i` times such a projection is spanned by products of
`S (i + 1)` with the relative commutant, through the projections of the neighbours of `K`.

## Main results

* `Canon.Subfactor.PopaClassification.IsTunnel.exists_rowHom`
* `Canon.Subfactor.PopaClassification.IsTunnel.exists_cover`

## See more

S. Popa, *Classification of amenable subfactors of type II*, Acta Math. 172 (1994).
-/

noncomputable section

open scoped ComplexOrder

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

namespace PopaClassification

namespace IsTunnel

variable {S : ℕ → Subfactor M} {e : ℕ → M} {lam : ℝ}

/-- For even `i` and `m` the algebra `N′ ∩ M_{m+2}` of a tower embeds in `M` with image in
`S n′ ∩ S i`, `n = i + m + 3`, taking the trace to the trace, the last Jones projection to `e i`
and `N′ ∩ M_{m+1}` onto `S n′ ∩ S (i + 1)`. -/
theorem exists_rowHom (h : IsTunnel S e lam) (hf : (S 1).HasFiniteIndex)
    (hext : (S 1).IsExtremal) (T : (S 1).JonesTower) {i m : ℕ} (hi : Even i) (hm : Even m) :
    ∃ Φ : T.evenRow (m + 3) →⋆ₐ[ℂ] M, Function.Injective Φ ∧
      (∀ X, Φ X ∈ relComm S i (i + m + 3)) ∧
      (∀ x, x ∈ relComm S (i + 1) (i + m + 3) ↔
        ∃ X, Φ (T.commutantIncl (Nat.zero_le (m + 2)) X) = x) ∧
      Φ (T.commutantProj (Nat.zero_le (m + 1))) = e i ∧
      ∀ X, tr (Φ X) = T.commutantTr (Nat.zero_le (m + 3)) X := by
  obtain ⟨c, hc⟩ : ∃ c, i + m + 4 = 2 * c := ⟨(i + m) / 2 + 2, by
    obtain ⟨a, rfl⟩ := hi
    obtain ⟨b, rfl⟩ := hm
    omega⟩
  set n := i + m + 3 with hn
  obtain ⟨f, hfinj, hf1, hfmul, hfstar, hftr, -, hfim, hfe⟩ := h.exists_regionMap hf hext T
  obtain ⟨F, hFinj, hF1, hFmul, hFstar, hFtr, hFim, hFe⟩ :=
    T.exists_regionReflection hext c
  have hmemf : ∀ x, f n x ∈ T.commutantRegion 0 (2 * c) := fun x => by
    have hx : f n x ∈ f n '' {y | (y : M) ∈ relComm S 0 n} := ⟨x, x.2, rfl⟩
    rw [hfim n 0 n (Nat.zero_le n) le_rfl] at hx
    exact T.commutantRegion_mono (Nat.zero_le _) (by omega) hx
  let gl : relComm S 0 n →ₗ[ℂ] T.Union := F.comp ((f n).codRestrict
    (T.commutantRegion 0 (2 * c)).toSubalgebra.toSubmodule hmemf)
  have hgl : ∀ x, gl x = F ⟨f n x, hmemf x⟩ := fun x => rfl
  have hg1 : gl 1 = 1 := by
    rw [hgl, show (⟨f n 1, hmemf 1⟩ : T.commutantRegion 0 (2 * c)) = 1 from Subtype.ext (hf1 n),
      hF1]
  have hgmul : ∀ x y, gl (x * y) = gl x * gl y := fun x y => by
    rw [hgl, show (⟨f n (x * y), hmemf _⟩ : T.commutantRegion 0 (2 * c)) =
      ⟨f n y, hmemf y⟩ * ⟨f n x, hmemf x⟩ from Subtype.ext (hfmul n x y), hFmul]
    rfl
  let g : relComm S 0 n →⋆ₐ[ℂ] T.Union :=
    { AlgHom.ofLinearMap gl hg1 hgmul with
      map_star' := fun x => by
        change gl (star x) = star (gl x)
        rw [hgl, show (⟨f n (star x), hmemf _⟩ : T.commutantRegion 0 (2 * c)) =
          star ⟨f n x, hmemf x⟩ from Subtype.ext (hfstar n x), hFstar]
        rfl }
  have hg : ∀ x, g x = F ⟨f n x, hmemf x⟩ := fun x => rfl
  have hinj : Function.Injective g := fun x y hxy =>
    hfinj n (congrArg Subtype.val (hFinj hxy))
  have himg : ∀ a a' j, a ≤ n → a' = a + 1 → a' + j = 2 * c → ∀ X : T.evenRow j,
      ∃ x : relComm S 0 n, (x : M) ∈ relComm S a n ∧ g x = T.toUnion j X := by
    intro a a' j ha ha' hj X
    have hX : T.toUnion j (X : T.obj j) ∈
        T.commutantRegion (2 * c - 2 * c) (2 * c - a') := by
      rw [Nat.sub_self, show 2 * c - a' = j by omega]
      exact (T.toUnion_mem_commutantRegion_iff _).2 X.2
    rw [← SetLike.mem_coe, ← hFim a' (2 * c) (by omega) le_rfl] at hX
    obtain ⟨y, hy, hyX⟩ := hX
    have hy' : (y : T.Union) ∈ f n '' {x | (x : M) ∈ relComm S a n} := by
      rw [hfim n a n ha le_rfl, ← ha', show n + 1 = 2 * c by omega]
      exact hy
    obtain ⟨x, hx, hxy⟩ := hy'
    exact ⟨x, hx, by rw [hg, show (⟨f n x, hmemf x⟩ : T.commutantRegion 0 (2 * c)) = y from
      Subtype.ext hxy, hyX]⟩
  let Ψ : T.evenRow (m + 3) →⋆ₐ[ℂ] T.Union :=
    (T.toUnion (m + 3)).comp (T.higherRelativeCommutant (Nat.zero_le (m + 3))).subtype
  have hΨ : ∀ X, Ψ X ∈ g.range := fun X => by
    obtain ⟨x, -, hx⟩ := himg i (i + 1) (m + 3) (by omega) rfl (by omega) X
    exact ⟨x, hx⟩
  let E := StarAlgEquiv.ofInjective g hinj
  let Φ : T.evenRow (m + 3) →⋆ₐ[ℂ] M :=
    (relComm S 0 n).subtype.comp ((E.symm : g.range →⋆ₐ[ℂ] relComm S 0 n).comp
      (Ψ.codRestrict g.range hΨ))
  have key : ∀ X (x : relComm S 0 n), g x = Ψ X → Φ X = x := fun X x hx => by
    refine congrArg Subtype.val ((E.symm_apply_eq).2 (Subtype.ext ?_))
    exact hx.symm
  have hgΦ : ∀ X, ∃ x : relComm S 0 n, (x : M) ∈ relComm S i n ∧ g x = Ψ X ∧ Φ X = x :=
    fun X => by
      obtain ⟨x, hx, hgx⟩ := himg i (i + 1) (m + 3) (by omega) rfl (by omega) X
      exact ⟨x, hx, hgx, key X x hgx⟩
  refine ⟨Φ, fun X Y hXY => ?_, fun X => ?_, fun x => ⟨fun hx => ?_, ?_⟩, ?_, fun X => ?_⟩
  · obtain ⟨x, -, hx, hx'⟩ := hgΦ X
    obtain ⟨y, -, hy, hy'⟩ := hgΦ Y
    obtain rfl : x = y := Subtype.ext (hx'.symm.trans (hXY.trans hy'))
    exact Subtype.ext (T.toUnion_injective _ (hx.symm.trans hy))
  · obtain ⟨x, hx, -, hx'⟩ := hgΦ X
    rw [hx']
    exact hx
  · obtain ⟨h1, h2⟩ := mem_relComm_iff.1 hx
    let x₀ : relComm S 0 n := ⟨x, mem_relComm_iff.2 ⟨h.top x, h2⟩⟩
    have hfx : f n x₀ ∈ f n '' {y | (y : M) ∈ relComm S (i + 1) n} := ⟨x₀, hx, rfl⟩
    rw [hfim n (i + 1) n (by omega) le_rfl] at hfx
    have hgx : g x₀ ∈ F '' {y | (y : T.Union) ∈ T.commutantRegion (i + 2) (2 * c)} := by
      rw [hg]
      exact ⟨⟨f n x₀, hmemf x₀⟩, T.commutantRegion_mono le_rfl (by omega) hfx, rfl⟩
    rw [hFim (i + 2) (2 * c) (by omega) le_rfl, SetLike.mem_coe, Nat.sub_self,
      show 2 * c - (i + 2) = m + 2 by omega] at hgx
    obtain ⟨X, hX, hXx⟩ := (T.mem_commutantRegion _).1 hgx
    exact ⟨⟨X, hX⟩, key _ x₀ (hXx.symm.trans (T.toUnion_incl _ X).symm)⟩
  · rintro ⟨X, rfl⟩
    obtain ⟨x, hx, hgx⟩ := himg (i + 1) (i + 2) (m + 2) (by omega) rfl (by omega) X
    rw [key _ x (hgx.trans (T.toUnion_incl _ (X : T.obj (m + 2))).symm)]
    exact hx
  · have hei : e i ∈ relComm S 0 n := mem_relComm_iff.2
      ⟨h.top _, fun y hy => h.commute i y (h.subset (by omega) hy)⟩
    refine key _ ⟨e i, hei⟩ ?_
    rw [hg]
    exact hFe (i + 1) (m + 1) ⟨f n ⟨e i, hei⟩, hmemf _⟩ (by omega)
      (hfe n i ⟨e i, hei⟩ (by omega) rfl)
  · obtain ⟨x, -, hx, hx'⟩ := hgΦ X
    rw [hx', ← hftr n x]
    exact ((hFtr ⟨f n x, hmemf x⟩).symm.trans (congrArg T.unionTr ((hg x).symm.trans hx))).trans
      (T.unionTr_toUnion _ _)

/-- The tunnel of a strongly amenable subfactor has, at every positive even level, finitely many
minimal projections `p` of a relative commutant, most of whose squared trace is carried by a set
`K` of them, such that `S i * p k` for `k ∈ K` is spanned by products of `S (i + 1)` and the
relative commutant through the `p`. -/
theorem exists_cover (h : IsTunnel S e lam) (hs : (S 1).IsStronglyAmenable) :
    ∀ i, Even i → 2 ≤ i → ∀ δ > (0 : ℝ), ∃ (n m : ℕ) (p : Fin m → M) (K : Finset (Fin m)),
      i + 1 ≤ n ∧ K.Nonempty ∧
      (∀ k, p k ∈ relComm S (i + 1) n ∧ IsStarProjection (p k) ∧ p k ≠ 0 ∧
        ∀ a ∈ relComm S (i + 1) n, ∃ c : ℂ, p k * a * p k = c • p k) ∧
      (∀ k k', k ≠ k' → ∀ a ∈ relComm S (i + 1) n, p k * a * p k' = 0) ∧
      (∑ k ∈ Kᶜ, (tr (p k)).re ^ 2 ≤ δ * ∑ k ∈ K, (tr (p k)).re ^ 2) ∧
      ∀ k ∈ K, ∀ y ∈ S i, ∃ (r : ℕ) (l : Fin r → Fin m) (z a : Fin r → M),
        (∀ s, z s ∈ S (i + 1) ∧ z s * p (l s) = z s ∧ a s ∈ relComm S i n ∧
          p (l s) * a s = a s ∧ a s * p k = a s) ∧ y * p k = ∑ s, z s * a s := by
  intro i hi _ δ hδ
  obtain ⟨-, -, hf, T, hnorm, -, -⟩ := hs
  have hext : (S 1).IsExtremal := IsAmenable.isExtremal ⟨hf, T, hnorm⟩
  obtain ⟨_, D, P, K, hm2, hle, hK, hPmin, hPorth, hPsum, hPK⟩ :=
    T.exists_folnerLevel hnorm hδ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hle
  have hm : Even m := (Nat.even_add.1 hm2).2 even_two
  obtain ⟨Φ, hΦinj, hΦmem, hΦiff, hΦe, hΦtr⟩ := h.exists_rowHom hf hext T hi hm
  have := T.finiteDimensional_evenRow
  have hrow := T.isRowData_evenRow
  set ι := T.commutantIncl (Nat.zero_le (m + 2)) with hι
  set p : Fin D → M := fun k => Φ (ι (P k)) with hp
  have hpmem : ∀ k, p k ∈ relComm S (i + 1) (i + m + 3) := fun k => (hΦiff _).2 ⟨P k, rfl⟩
  have hpproj : ∀ k, IsStarProjection (p k) := fun k => ((hPmin k).1.map ι).map Φ
  have htr : ∀ k, tr (p k) = tr (P k : T.obj (m + 2)) := fun k =>
    (hΦtr _).trans (hrow.trace_map (m + 2) (P k))
  refine ⟨i + m + 3, D, p, K, by omega, hK, fun k => ⟨hpmem k, hpproj k, fun h0 => ?_, ?_⟩,
    fun k k' hkk a ha => ?_, by simpa only [htr] using hPsum, fun k hk y hy => ?_⟩
  · exact (hPmin k).2.1 (hrow.map_injective (m + 2)
      (hΦinj (h0.trans (by rw [map_zero, map_zero]))))
  · intro a ha
    obtain ⟨X, rfl⟩ := (hΦiff a).1 ha
    obtain ⟨c, hc⟩ := (hPmin k).exists_mul_mul_eq_smul (hrow.trace_pos _) X
    exact ⟨c, by simp only [hp, ← map_mul, hc, map_smul]⟩
  · obtain ⟨X, rfl⟩ := (hΦiff a).1 ha
    simp only [hp, ← map_mul, hPorth k k' hkk X, map_zero]
  · obtain ⟨hPI, hPq⟩ := hPK k hk
    let V : Submodule ℂ M := Submodule.span ℂ {x | ∃ (l : Fin D) (z a : M),
      (z ∈ S (i + 1) ∧ z * p l = z ∧ a ∈ relComm S i (i + m + 3) ∧
        p l * a = a ∧ a * p k = a) ∧ x = z * a}
    -- `S (i + 1)` times the row, cut by `p k`, lies in the span
    have hbase : ∀ z ∈ S (i + 1), ∀ C, z * Φ (C * ι (P k)) ∈ V := by
      intro z hz C
      obtain ⟨r, q, hq, -, hsum⟩ := exists_isMinimalProjection_sum_eq (p := (1 : T.evenRow (m + 2)))
        (.one _)
      have h1 : z * Φ (C * ι (P k)) = ∑ t, z * Φ (ι (q t) * C * ι (P k)) := by
        simp only [mul_assoc (ι (q _))]
        rw [← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, ← map_sum, hsum, map_one, one_mul]
      rw [h1]
      refine Submodule.sum_mem _ fun t _ => ?_
      by_cases h0 : ι (q t) * C * ι (P k) = 0
      · rw [h0, map_zero, mul_zero]
        exact V.zero_mem
      · obtain ⟨l, u, hu, hu'⟩ := hPq (q t) (hq t) ⟨C, h0⟩
        obtain ⟨w, -, hv, hvl, -⟩ :=
          exists_supported_partialIsometry (hPmin l).1 (hq t).1 hu hu'
        have hlv : P l * star w = star w := by
          simpa [(hPmin l).1.isSelfAdjoint.star_eq] using congrArg star hvl
        refine Submodule.subset_span
          ⟨l, z * Φ (ι w), Φ (ι (star w) * C * ι (P k)), ⟨?_, ?_, hΦmem _, ?_, ?_⟩, ?_⟩
        · exact mul_mem hz (mem_relComm_iff.1 ((hΦiff _).2 ⟨_, rfl⟩)).1
        · simp only [hp, mul_assoc, ← map_mul, hvl]
        · simp only [hp, ← mul_assoc, ← map_mul, hlv]
        · simp only [hp, mul_assoc, ← map_mul, (hPmin k).1.isIdempotentElem.eq]
        · rw [mul_assoc z, ← map_mul Φ, ← mul_assoc (ι w), ← mul_assoc (ι w),
            ← map_mul ι, hv]
    have hspan : ∀ X ∈ basicIdeal (A := T.evenRow) (fun j => T.commutantProj (Nat.zero_le j))
        (m + 3), y * (Φ X * p k) ∈ V := fun X hX => by
      induction hX using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨⟨a, b⟩, rfl⟩ := hx
        obtain ⟨z, hz, hze⟩ := h.exists_mul_proj_eq i
          (mul_mem hy (mem_relComm_iff.1 (hΦmem a)).1)
        have := hbase z hz (T.commutantProj (Nat.zero_le (m + 1)) * b)
        rw [map_mul, map_mul, hΦe] at this
        simp only [map_mul, hΦe, ← mul_assoc] at this ⊢
        rwa [hze]
      | zero => simp
      | add _ _ _ _ hx hy => rw [map_add, add_mul, mul_add]; exact V.add_mem hx hy
      | smul c _ _ hx =>
        rw [map_smul, smul_mul_assoc, mul_smul_comm]
        exact V.smul_mem c hx
    have hy' : y * p k ∈ V := by
      have := hspan _ hPI
      rwa [show Φ (T.commutantIncl _ (P k)) = p k from rfl,
        (hpproj k).isIdempotentElem.eq] at this
    obtain ⟨r, c, x, hx⟩ := Submodule.mem_span_set'.1 hy'
    choose l z a hza heq using fun s => (x s).2
    refine ⟨r, l, fun s => c s • z s, a, fun s => ?_, ?_⟩
    · obtain ⟨hz, hzp, ha, hpa, hap⟩ := hza s
      exact ⟨(S (i + 1)).toStarSubalgebra.smul_mem hz _, by rw [smul_mul_assoc, hzp], ha, hpa,
        hap⟩
    · rw [← hx]
      exact Finset.sum_congr rfl fun s _ => by rw [heq s, smul_mul_assoc]

end IsTunnel

end PopaClassification

end Canon.Subfactor

end
