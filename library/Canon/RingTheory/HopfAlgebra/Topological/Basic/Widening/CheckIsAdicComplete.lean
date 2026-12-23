import Canon.RingTheory.HopfAlgebra.Topological.Basic

noncomputable section

namespace Module.TopologicallyFree

universe u v

variable {k : Type u} [Field k]

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}

/-- A topologically free `k⟦h⟧`-module `H` (`H ≅ A[[h]]` for a `k`-vector space `A`) is h-adically
complete and separated: the completion map `H → lim_n H / hⁿ H` is bijective. In `A[[h]]` the
submodule `hⁿ A[[h]]` is the set of series whose coefficients of `h⁰, …, hⁿ⁻¹` vanish; a series
in every `hⁿ A[[h]]` is `0`, and a sequence `(f_n)` with `f_m ≡ f_n` modulo `hᵐ` for `m ≤ n` has
the limit whose coefficient of `hⁱ` is that of `f_{i+1}`. Both facts pass along `A[[h]] ≅ H`.
In particular the field `isAdicComplete` of `TopologicalHopfAlgebra` is implied by its field
`topologicallyFree`.
See more: Habiro–Lê, *Unified quantum invariants for integral homology spheres associated with
simple Lie algebras*, §2.2, p. 14.
Catalogue: qt-def-hopf-algebra-3. -/
theorem isAdicComplete {H : Type v} [AddCommGroup H] [Module (PowerSeries k) H] :
    Module.TopologicallyFree k H → IsAdicComplete 𝔥 H := by
  rintro ⟨A, _, _, ⟨e⟩⟩
  have mem : ∀ {M : Type v} [AddCommGroup M] [Module (PowerSeries k) M] (n : ℕ) (x : M),
      x ∈ (𝔥 ^ n • ⊤ : Submodule (PowerSeries k) M) ↔
        ∃ y : M, (PowerSeries.X : PowerSeries k) ^ n • y = x := by
    intro M _ _ n x
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and]
  have coeff_sub : ∀ (x y : PowerSeriesModule k A) (i : ℕ),
      PowerSeriesModule.coeff i (x - y) =
        PowerSeriesModule.coeff i x - PowerSeriesModule.coeff i y := fun _ _ _ => rfl
  have ext : ∀ x y : PowerSeriesModule k A,
      (∀ i, PowerSeriesModule.coeff i x = PowerSeriesModule.coeff i y) → x = y :=
    fun x y h => HahnModule.ext (R := k) x y (funext h)
  have exists_coeff : ∀ c : ℕ → A,
      ∃ y : PowerSeriesModule k A, ∀ j, PowerSeriesModule.coeff j y = c j :=
    fun c => ⟨HahnModule.of k ⟨c, Set.isPWO_of_wellQuasiOrderedLE _⟩, fun _ => rfl⟩
  have shift : ∀ (n i : ℕ) (y : PowerSeriesModule k A),
      PowerSeriesModule.coeff i ((PowerSeries.X : PowerSeries k) ^ n • y) =
        if n ≤ i then PowerSeriesModule.coeff (i - n) y else 0 := by
    intro n i y
    unfold PowerSeriesModule.coeff
    change ((HahnModule.of k).symm (HahnSeries.ofPowerSeries ℕ k (PowerSeries.X ^ n) •
      HahnModule.of k ((HahnModule.of k).symm y))).coeff i = _
    rw [HahnSeries.ofPowerSeries_X_pow, Nat.cast_id]
    split_ifs with h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      have hj := HahnModule.coeff_single_smul_vadd (r := (1 : k))
        (x := HahnModule.of k ((HahnModule.of k).symm y)) (a := j) (b := n)
      rw [vadd_eq_add, one_smul] at hj
      exact hj
    · rw [HahnModule.coeff_smul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      rw [Finset.mem_vaddAntidiagonal] at hij
      obtain ⟨h1, -, h3⟩ := hij
      have h1' := HahnSeries.eq_of_mem_support_single h1
      rw [vadd_eq_add] at h3
      omega
  have memA : ∀ (n : ℕ) (x : PowerSeriesModule k A),
      x ∈ (𝔥 ^ n • ⊤ : Submodule (PowerSeries k) (PowerSeriesModule k A)) ↔
        ∀ i < n, PowerSeriesModule.coeff i x = 0 := by
    intro n x
    rw [mem]
    constructor
    · rintro ⟨y, rfl⟩ i hi
      rw [shift, if_neg (by omega)]
    · intro hx
      obtain ⟨y, hy⟩ := exists_coeff fun j => PowerSeriesModule.coeff (j + n) x
      refine ⟨y, ext _ _ fun i => ?_⟩
      rw [shift]
      split_ifs with h
      · rw [hy, Nat.sub_add_cancel h]
      · exact (hx i (by omega)).symm
  have transfer : ∀ (n : ℕ) (x : H), x ∈ (𝔥 ^ n • ⊤ : Submodule (PowerSeries k) H) ↔
      e.symm x ∈ (𝔥 ^ n • ⊤ : Submodule (PowerSeries k) (PowerSeriesModule k A)) := by
    intro n x
    rw [mem, mem]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e.symm y, (e.symm.map_smul _ _).symm⟩
    · rintro ⟨y, hy⟩
      exact ⟨e y, by rw [← e.map_smul, hy, e.apply_symm_apply]⟩
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    have h0 : e.symm x = 0 := ext _ _ fun i =>
      (memA (i + 1) _).1 ((transfer (i + 1) x).1 (by simpa using SModEq.sub_mem.mp (hx (i + 1))))
        i (Nat.lt_succ_self i)
    simpa using congrArg e h0
  · intro f hf
    have hg : ∀ {m n : ℕ}, m ≤ n → ∀ i < m,
        PowerSeriesModule.coeff i (e.symm (f m)) = PowerSeriesModule.coeff i (e.symm (f n)) := by
      intro m n hmn i hi
      have h := (memA m (e.symm (f m) - e.symm (f n))).1
        (by rw [← map_sub]; exact (transfer m _).1 (SModEq.sub_mem.mp (hf hmn))) i hi
      rwa [coeff_sub, sub_eq_zero] at h
    obtain ⟨L, hL⟩ := exists_coeff fun i => PowerSeriesModule.coeff i (e.symm (f (i + 1)))
    refine ⟨e L, fun n => SModEq.sub_mem.mpr ((transfer n _).2 ?_)⟩
    rw [map_sub, e.symm_apply_apply]
    refine (memA n _).2 fun i hi => ?_
    rw [coeff_sub, sub_eq_zero, hL]
    exact (hg (Nat.succ_le_of_lt hi) i (Nat.lt_succ_self i)).symm

end Module.TopologicallyFree
