import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.GradedCenter
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.LeadingTerms
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.EndCentral

/-!
# The rank of a skein algebra over its centre from leading-term data

Let leading-term data of skein algebras decompose into simple loops, with peripheral loops among
the basis members and commuting loops in cubic relations with partners. The rank over the centre
is then the squared product of the orders of the relations, either when a Chebyshev–Frobenius
homomorphism has central values, or when its values on a part of class zero transferred to its
source are central and the classes are at most as many as the count asks.

## Main results

* `Canon.IsChebyshevThreading.rankOverCenter_eq_of_data`
* `Canon.IsChebyshevThreading.exists_threading_degreeZero`
* `Canon.IsChebyshevThreading.rankOverCenter_eq_of_graded_data`
-/

noncomputable section

open Module Finset
open scoped Manifold ContDiff

namespace Canon

open StandardFaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {k : Type*} [Field k] {ι : Type*} [Finite ι] {S : Shape ι}

omit [Finite ι] in
/-- A basis member that is a multiple of a peripheral loop is central. -/
theorem StandardFaces.Data.basis_mem_center_of_peripheral (hE : finrank ℝ E = 2) {ζ : kˣ}
    (DA : Data S k (SkeinAlgebra o k ζ)) {s : S.L}
    (hs : ∃ P : SimpleClosedCurve I F, P.IsPeripheral ∧
      ∃ b : k, DA.basis s = b • P.skein o k ζ) :
    DA.basis s ∈ Subring.center (SkeinAlgebra o k ζ) := by
  obtain ⟨P, hP, b, hb⟩ := hs
  rw [hb]
  have hc : P.skein o k ζ ∈ Subalgebra.center k (SkeinAlgebra o k ζ) :=
    SkeinAlgebra.peripheralSkeins_subset_center hE o k ζ ⟨P, hP, rfl⟩
  exact Subring.mem_center_iff.2 (Subalgebra.mem_center_iff.1 (Subalgebra.smul_mem _ hc b))

/-- **The rank over the centre from data.** -/
theorem IsChebyshevThreading.rankOverCenter_eq_of_data (hE : finrank ℝ E = 2) {N : ℕ} [NeZero N]
    {ε ζ : kˣ} {Ch : SkeinAlgebra o k ε →ₐ[k] SkeinAlgebra o k ζ} (hCh : IsChebyshevThreading N Ch)
    (hcomm : ∀ x y : SkeinAlgebra o k ε, x * y = y * x) [IsDomain (SkeinAlgebra o k ε)]
    (hcentral : ∀ x, Ch x ∈ Subalgebra.center k (SkeinAlgebra o k ζ))
    (DC : Data S k (SkeinAlgebra o k ε)) (DA : Data S k (SkeinAlgebra o k ζ))
    (hloops : ∀ s : S.L, ∃ l : List S.L,
      (s : ι → ℕ) = (l.map fun t : S.L => (t : ι → ℕ)).sum ∧
      (∀ t ∈ l, 0 < S.weight t ∧ ∃ (γ : SimpleClosedCurve I F) (a b : k), a ≠ 0 ∧ b ≠ 0 ∧
        DC.basis t = a • γ.skein o k ε ∧ DA.basis t = b • γ.skein o k ζ) ∧
      ∃ c : k, c ≠ 0 ∧ DC.basis s = c • (l.map DC.basis).prod)
    {p : ℕ} (d : Fin p → S.L)
    (hd : ∀ j, ∃ P : SimpleClosedCurve I F, P.IsPeripheral ∧
      ∃ b : k, DA.basis (d j) = b • P.skein o k ζ)
    (hadd : ∀ s ∈ S.L, ∀ j, s + d j ∈ S.L)
    (hmod : ∀ r r' : Fin p → Fin N, ∀ a ∈ S.L, ∀ b ∈ S.L,
      ∑ j, (r j : ℕ) • (d j : ι → ℕ) + N • a = ∑ j, (r' j : ℕ) • (d j : ι → ℕ) + N • b → r = r')
    {K : ℕ} (γ : Fin K → S.L) (hγ : ∀ i, (γ i : ι → ℕ) ≠ 0) (hγsum : ∑ i, (γ i : ι → ℕ) ∈ S.L)
    (e : Fin K → SkeinAlgebra o k ζ) (he : ∀ i, e i ≠ 0) (q a : Fin K → k) (hq : ∀ i, q i ≠ 0)
    (n : Fin K → ℕ) (hn : ∀ i, n i ≤ orderOf (q i))
    (hrel : ∀ i, DA.basis (γ i) * DA.basis (γ i) * e i -
      (q i + (q i)⁻¹) • (DA.basis (γ i) * e i * DA.basis (γ i)) +
        e i * DA.basis (γ i) * DA.basis (γ i) = a i • e i)
    (hcγe : ∀ i j, i ≠ j → DA.basis (γ i) * e j = e j * DA.basis (γ i))
    (hcc : ∀ i j, DA.basis (γ i) * DA.basis (γ j) = DA.basis (γ j) * DA.basis (γ i))
    (hdim : N ^ S.dim = N ^ p * (∏ i, n i) ^ 2) :
    IsDomain (SkeinAlgebra o k ζ) ∧
      rankOverCenter (SkeinAlgebra o k ζ) = (((∏ i, n i) ^ 2 : ℕ) : Cardinal) := by
  let : CommRing (SkeinAlgebra o k ε) :=
    { (inferInstance : Ring (SkeinAlgebra o k ε)) with mul_comm := hcomm }
  let : Algebra (SkeinAlgebra o k ε) (SkeinAlgebra o k ζ) :=
    Ch.toRingHom.toAlgebra' fun c x => (Subalgebra.mem_center_iff.1 (hcentral c) x).symm
  have : IsScalarTower k (SkeinAlgebra o k ε) (SkeinAlgebra o k ζ) :=
    IsScalarTower.of_algebraMap_eq fun r => (Ch.commutes r).symm
  have hthr : Data.IsThreading DC DA N := fun s => by
    obtain ⟨l, hs, hl, c, hc, hprod⟩ := hloops s
    rw [show (RingHom.smulOneHom (DC.basis s) : SkeinAlgebra o k ζ) = Ch (DC.basis s) from
      mul_one _]
    exact hCh.exists_leading DC DA s l hs hl hc hprod
  have := Data.noZeroDivisors_of_threading hthr
  have : Nontrivial (SkeinAlgebra o k ζ) := ⟨⟨_, _, DA.basis.ne_zero ⟨0, S.zero_std⟩⟩⟩
  exact ⟨NoZeroDivisors.to_isDomain _, Data.rankOverCenter_eq_prod hthr d
    (fun j => DA.basis_mem_center_of_peripheral hE (hd j)) hadd hmod γ hγ hγsum e he q a hq n hn
    hrel hcγe hcc hdim⟩

omit [I.Boundaryless] [T2Space F] [Finite ι] in
/-- Data carried from the part of class zero at `ε₀` to `ε` and threaded from there make that part
a source of central scalars of class zero which are threaded with factor `N`. -/
theorem IsChebyshevThreading.exists_threading_degreeZero {N : ℕ} [NeZero N] {ε₀ ε ζ : kˣ}
    {Ch : SkeinAlgebra o k ε →ₐ[k] SkeinAlgebra o k ζ} (hCh : IsChebyshevThreading N Ch)
    (DC : Data S k (SkeinAlgebra o k ε₀)) (DM : Data S k (SkeinAlgebra o k ε))
    (DA : Data S k (SkeinAlgebra o k ζ))
    {G : Type*} [AddCommGroup G] [Finite G] (h2 : ∀ g : G, 2 • g = 0) {cls : (ι → ℕ) →+ G}
    (hC : DC.IsGraded cls) (hA : DA.IsGraded cls)
    (T : SkeinAlgebra o k ε₀ →ₗ[k] SkeinAlgebra o k ε) (hT1 : T 1 = 1)
    (hTmul : ∀ x ∈ Data.degreeZero hC, ∀ y ∈ Data.degreeZero hC, T (x * y) = T x * T y)
    (hTb : ∀ s : (S.degreeZero cls).L, ∃ u : k, u ≠ 0 ∧
      T (DC.basis ⟨(s : ι → ℕ), s.2.1⟩) = u • DM.basis ⟨(s : ι → ℕ), s.2.1⟩)
    (hcentral : ∀ s : (S.degreeZero cls).L,
      Ch (DM.basis ⟨(s : ι → ℕ), s.2.1⟩) ∈ Subalgebra.center k (SkeinAlgebra o k ζ))
    (hloops : ∀ s : S.L, ∃ l : List S.L,
      (s : ι → ℕ) = (l.map fun t : S.L => (t : ι → ℕ)).sum ∧
      (∀ t ∈ l, 0 < S.weight t ∧ ∃ (γ : SimpleClosedCurve I F) (a b : k), a ≠ 0 ∧ b ≠ 0 ∧
        DM.basis t = a • γ.skein o k ε ∧ DA.basis t = b • γ.skein o k ζ) ∧
      ∃ c : k, c ≠ 0 ∧ DM.basis s = c • (l.map DM.basis).prod) :
    ∃ Φ : Data.degreeZero hC →ₐ[k] SkeinAlgebra o k ζ,
      (∀ x, Φ x = Ch (T x)) ∧ (∀ x, Φ x ∈ Subalgebra.center k (SkeinAlgebra o k ζ)) ∧
      (∀ x, Φ x ∈ Data.degreeZero hA) ∧
      ∀ s : (S.degreeZero cls).L, ∃ u : k, u ≠ 0 ∧
        DA.deg (Φ ((Data.degreeZeroData hC).basis s) -
          u • DA.basis ⟨N • (s : ι → ℕ), S.nsmul_std N s s.2.1⟩) <
            ((N * S.weight s : ℕ) : WithBot ℕ) := by
  let Φ : Data.degreeZero hC →ₐ[k] SkeinAlgebra o k ζ := AlgHom.ofLinearMap
    ((Ch.toLinearMap.comp T).comp (Data.degreeZero hC).val.toLinearMap)
    (show Ch (T 1) = 1 by rw [hT1, map_one])
    fun x y => show Ch (T (x * y)) = Ch (T x) * Ch (T y) by rw [hTmul x x.2 y y.2, map_mul]
  refine ⟨Φ, fun _ => rfl, fun c => Data.mem_of_basis_mem_degreeZero hC (Ch.toLinearMap.comp T)
    (Subalgebra.center k (SkeinAlgebra o k ζ)).toSubmodule (fun s => by
      obtain ⟨u, -, hu⟩ := hTb s
      rw [LinearMap.comp_apply, hu, map_smul]
      exact Submodule.smul_mem _ _ (hcentral s)) c.2,
    fun c => Data.mem_of_basis_mem_degreeZero hC (Ch.toLinearMap.comp T)
      (Data.degreeZero hA).toSubmodule (fun s => by
        obtain ⟨u, -, hu⟩ := hTb s
        rw [LinearMap.comp_apply, hu, map_smul]
        refine Submodule.smul_mem _ _ (fun x hx => ?_)
        rw [hCh.isHomogeneous_map_basis DM DA h2 hA hloops ⟨s, s.2.1⟩ x hx, s.2.2, nsmul_zero])
        c.2,
    fun s => ?_⟩
  obtain ⟨l, hs, hl, c, hc, hprod⟩ := hloops ⟨s, s.2.1⟩
  obtain ⟨v, hv, hvd⟩ := hCh.exists_leading DM DA ⟨s, s.2.1⟩ l hs hl hc hprod
  obtain ⟨u, hu, hub⟩ := hTb s
  refine ⟨u * v, mul_ne_zero hu hv, lt_of_le_of_lt ?_ hvd⟩
  have hval : Φ ((Data.degreeZeroData hC).basis s) =
      u • Ch (DM.basis ⟨(s : ι → ℕ), s.2.1⟩) := by
    show Ch (T ((Data.degreeZeroData hC).basis s : SkeinAlgebra o k ε₀)) = _
    rw [Data.degreeZeroData_basis hC, hub, map_smul]
  rw [hval, mul_smul, ← smul_sub]
  exact DA.deg_smul_le _ _

/-- **The rank over the centre from graded data.** The part of class zero at `ε₀` is carried to
the algebra at `ε` and threaded from there. -/
theorem IsChebyshevThreading.rankOverCenter_eq_of_graded_data (hE : finrank ℝ E = 2) {N : ℕ}
    [NeZero N] {ε₀ ε ζ : kˣ} {Ch : SkeinAlgebra o k ε →ₐ[k] SkeinAlgebra o k ζ}
    (hCh : IsChebyshevThreading N Ch)
    (hcomm : ∀ x y : SkeinAlgebra o k ε₀, x * y = y * x) [IsDomain (SkeinAlgebra o k ε₀)]
    (DC : Data S k (SkeinAlgebra o k ε₀)) (DM : Data S k (SkeinAlgebra o k ε))
    (DA : Data S k (SkeinAlgebra o k ζ))
    {G : Type*} [AddCommGroup G] [Finite G] (h2 : ∀ g : G, 2 • g = 0) {cls : (ι → ℕ) →+ G}
    (hC : DC.IsGraded cls) (hA : DA.IsGraded cls)
    (T : SkeinAlgebra o k ε₀ →ₗ[k] SkeinAlgebra o k ε) (hT1 : T 1 = 1)
    (hTmul : ∀ x ∈ Data.degreeZero hC, ∀ y ∈ Data.degreeZero hC, T (x * y) = T x * T y)
    (hTb : ∀ s : (S.degreeZero cls).L, ∃ u : k, u ≠ 0 ∧
      T (DC.basis ⟨(s : ι → ℕ), s.2.1⟩) = u • DM.basis ⟨(s : ι → ℕ), s.2.1⟩)
    (hcentral : ∀ s : (S.degreeZero cls).L,
      Ch (DM.basis ⟨(s : ι → ℕ), s.2.1⟩) ∈ Subalgebra.center k (SkeinAlgebra o k ζ))
    (hloops : ∀ s : S.L, ∃ l : List S.L,
      (s : ι → ℕ) = (l.map fun t : S.L => (t : ι → ℕ)).sum ∧
      (∀ t ∈ l, 0 < S.weight t ∧ ∃ (γ : SimpleClosedCurve I F) (a b : k), a ≠ 0 ∧ b ≠ 0 ∧
        DM.basis t = a • γ.skein o k ε ∧ DA.basis t = b • γ.skein o k ζ) ∧
      ∃ c : k, c ≠ 0 ∧ DM.basis s = c • (l.map DM.basis).prod)
    {p : ℕ} (d : Fin p → S.L)
    (hd : ∀ j, ∃ P : SimpleClosedCurve I F, P.IsPeripheral ∧
      ∃ b : k, DA.basis (d j) = b • P.skein o k ζ)
    (hadd : ∀ s ∈ S.L, ∀ j, s + d j ∈ S.L)
    (R : Finset (Fin p → ℕ)) (hR : R.Nonempty)
    (hmod : ∀ r ∈ R, ∀ r' ∈ R, ∀ a ∈ S.L, ∀ b ∈ S.L, cls a = 0 → cls b = 0 →
      ∑ j, r j • (d j : ι → ℕ) + N • a = ∑ j, r' j • (d j : ι → ℕ) + N • b → r = r')
    {K : ℕ} (γ : Fin K → S.L) (hγ : ∀ i, (γ i : ι → ℕ) ≠ 0) (hγsum : ∑ i, (γ i : ι → ℕ) ∈ S.L)
    (e : Fin K → SkeinAlgebra o k ζ) (he : ∀ i, e i ≠ 0) (q a : Fin K → k) (hq : ∀ i, q i ≠ 0)
    (n : Fin K → ℕ) (hn : ∀ i, n i ≤ orderOf (q i))
    (hrel : ∀ i, DA.basis (γ i) * DA.basis (γ i) * e i -
      (q i + (q i)⁻¹) • (DA.basis (γ i) * e i * DA.basis (γ i)) +
        e i * DA.basis (γ i) * DA.basis (γ i) = a i • e i)
    (hcγe : ∀ i j, i ≠ j → DA.basis (γ i) * e j = e j * DA.basis (γ i))
    (hcc : ∀ i j, DA.basis (γ i) * DA.basis (γ j) = DA.basis (γ j) * DA.basis (γ i))
    (P : Finset G) (hP : ∀ s : S.L, cls s ∈ P)
    (hcount : P.card * N ^ S.dim ≤ R.card * (∏ i, n i) ^ 2) :
    IsDomain (SkeinAlgebra o k ζ) ∧
      rankOverCenter (SkeinAlgebra o k ζ) = (((∏ i, n i) ^ 2 : ℕ) : Cardinal) := by
  let : CommRing (SkeinAlgebra o k ε₀) :=
    { (inferInstance : Ring (SkeinAlgebra o k ε₀)) with mul_comm := hcomm }
  obtain ⟨Φ, -, hΦc, hzero, hlead⟩ :=
    hCh.exists_threading_degreeZero DC DM DA h2 hC hA T hT1 hTmul hTb hcentral hloops
  let : Algebra (Data.degreeZero hC) (SkeinAlgebra o k ζ) :=
    Φ.toRingHom.toAlgebra' fun c x => (Subalgebra.mem_center_iff.1 (hΦc c) x).symm
  have : IsScalarTower k (Data.degreeZero hC) (SkeinAlgebra o k ζ) :=
    IsScalarTower.of_algebraMap_eq fun r => (Φ.commutes r).symm
  exact ⟨Data.isDomain_of_degreeZero_threading hA hzero hlead,
    Data.rankOverCenter_eq_prod_of_isGraded hA hzero hlead
      (fun s hs => DC.exists_isFace_rank_eq_dim_mem hs) d
      (fun j => DA.basis_mem_center_of_peripheral hE (hd j)) hadd R hR hmod γ hγ hγsum e he q a hq
      n hn hrel hcγe hcc P hP hcount⟩

end Canon

end
