import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CrossingSwitch
import Canon.Other.Proofs.Lemmas.Skein.Center.Superset
import Canon.Other.Proofs.Lemmas.Skein.Center.ExactCubicPartners
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.FiniteType
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Existence
import Canon.Other.Proofs.Lemmas.Skein.Center.ClassicalDimension
import Canon.Other.Proofs.Lemmas.Skein.Center.RankOfData
import Mathlib.Analysis.Complex.Basic

/-!
# The dimension over the centre at a root of unity from data of a surface

Let `ζ` be a root of unity with `m` the order of `ζ⁴`, let skein algebras carry leading-term data
of one shape of dimension `6g + 3p - 6` with `p` peripheral members independent modulo `m`, and
let `g` loops have partners meeting them once and `2g + p - 3` further ones partners meeting them
twice. Then the dimension over the centre is `m ^ (6g + 2p - 6)` if four does not divide the
order of `ζ`, and `2 ^ (2g)` times that if it does and the basis attains at most `2 ^ (2g)` classes
of the grading, as for parities of intersection numbers, for which peripheral loops have class zero.

## Main results

* `Canon.SkeinAlgebra.rankOverCenter_of_not_four_dvd`
* `Canon.SkeinAlgebra.rankOverCenter_of_four_dvd`
* `Canon.SkeinAlgebra.rankOverCenter_of_isPuncturedClosedSurface`
-/

noncomputable section

open Finset
open scoped Manifold ContDiff

namespace Canon

open StandardFaces

/-- The orders of `ζ²` and `ζ⁴` at a root of unity whose order four divides. -/
theorem orderOf_sq_of_four_dvd {G : Type*} [Monoid G] {ζ : G} (hζ : IsOfFinOrder ζ)
    (h4 : 4 ∣ orderOf ζ) : orderOf (ζ ^ 2) = 2 * orderOf (ζ ^ 4) := by
  obtain ⟨m, hm⟩ := h4
  rw [hζ.orderOf_pow, hζ.orderOf_pow, hm, Nat.gcd_eq_right (Dvd.intro (2 * m) (by ring)),
    Nat.gcd_eq_right (Dvd.intro m rfl)]
  omega

/-- The order of `ζ⁴` is at most that of `ζ²`. -/
theorem orderOf_pow_four_le {G : Type*} [Monoid G] {ζ : G} (hζ : IsOfFinOrder ζ) :
    orderOf (ζ ^ 4) ≤ orderOf (ζ ^ 2) := by
  refine Nat.le_of_dvd hζ.pow.orderOf_pos ?_
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  exact orderOf_pow_dvd 2

namespace SkeinAlgebra

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡 2) F} {ζ : ℂˣ}
  {ι : Type*} [Finite ι] {S : Shape ι}

/-- **The dimension over the centre when four does not divide the order.** -/
theorem rankOverCenter_of_not_four_dvd {g p : ℕ} (hgp : 3 ≤ 2 * g + p) (hζ : IsOfFinOrder ζ)
    (h4 : ¬4 ∣ orderOf ζ)
    {Ch : SkeinAlgebra o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) →ₐ[ℂ] SkeinAlgebra o ℂ ζ}
    (hCh : IsChebyshevThreading (orderOf (ζ ^ 4)) Ch)
    [IsDomain (SkeinAlgebra o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)))]
    (hcomm : ∀ x y : SkeinAlgebra o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)), x * y = y * x)
    (DM : Data S ℂ (SkeinAlgebra o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2))))
    (DA : Data S ℂ (SkeinAlgebra o ℂ ζ))
    (hloops : ∀ s : S.L, ∃ l : List S.L,
      (s : ι → ℕ) = (l.map fun t : S.L => (t : ι → ℕ)).sum ∧
      (∀ t ∈ l, 0 < S.weight t ∧ ∃ (γ : SimpleClosedCurve (𝓡 2) F) (a b : ℂ), a ≠ 0 ∧ b ≠ 0 ∧
        DM.basis t = a • γ.skein o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) ∧
          DA.basis t = b • γ.skein o ℂ ζ) ∧
      ∃ c : ℂ, c ≠ 0 ∧ DM.basis s = c • (l.map DM.basis).prod)
    (hdim : S.dim = 6 * g + 3 * p - 6) (d : Fin p → S.L)
    (hd : ∀ j, ∃ P : SimpleClosedCurve (𝓡 2) F, P.IsPeripheral ∧
      ∃ b : ℂ, DA.basis (d j) = b • P.skein o ℂ ζ)
    (hadd : ∀ s ∈ S.L, ∀ j, s + d j ∈ S.L)
    (hmod : ∀ r r' : Fin p → Fin (orderOf (ζ ^ 4)), ∀ a ∈ S.L, ∀ b ∈ S.L,
      ∑ j, (r j : ℕ) • (d j : ι → ℕ) + orderOf (ζ ^ 4) • a =
        ∑ j, (r' j : ℕ) • (d j : ι → ℕ) + orderOf (ζ ^ 4) • b → r = r')
    (c : Fin g ⊕ Fin (2 * g + p - 3) → S.L) (hc : ∀ i, (c i : ι → ℕ) ≠ 0)
    (hcsum : ∑ i, (c i : ι → ℕ) ∈ S.L)
    (δ : Fin g ⊕ Fin (2 * g + p - 3) → SkeinAlgebra o ℂ ζ)
    (honce : ∀ i, δ (.inl i) ≠ 0 ∧ ∃ a : ℂ,
      DA.basis (c (.inl i)) * DA.basis (c (.inl i)) * δ (.inl i) -
          ((ζ : ℂ) ^ 2 + ((ζ : ℂ) ^ 2)⁻¹) •
            (DA.basis (c (.inl i)) * δ (.inl i) * DA.basis (c (.inl i))) +
        δ (.inl i) * DA.basis (c (.inl i)) * DA.basis (c (.inl i)) = a • δ (.inl i))
    (htwice : ∀ i, ((ζ : ℂ) ^ 4 ≠ 1 →
        DA.basis (c (.inr i)) * δ (.inr i) ≠ δ (.inr i) * DA.basis (c (.inr i))) ∧
      ∃ a : ℂ, Commute (DA.basis (c (.inr i)))
        (DA.basis (c (.inr i)) * DA.basis (c (.inr i)) * δ (.inr i) -
            ((ζ : ℂ) ^ 4 + ((ζ : ℂ) ^ 4)⁻¹) •
              (DA.basis (c (.inr i)) * δ (.inr i) * DA.basis (c (.inr i))) +
          δ (.inr i) * DA.basis (c (.inr i)) * DA.basis (c (.inr i)) - a • δ (.inr i)))
    (hcδ : ∀ i j, i ≠ j → DA.basis (c i) * δ j = δ j * DA.basis (c i))
    (hcc : ∀ i j, DA.basis (c i) * DA.basis (c j) = DA.basis (c j) * DA.basis (c i)) :
    IsDomain (SkeinAlgebra o ℂ ζ) ∧ rankOverCenter (SkeinAlgebra o ℂ ζ) =
      ((orderOf (ζ ^ 4) ^ (6 * g + 2 * p - 6) : ℕ) : Cardinal) := by
  have hm : 0 < orderOf (ζ ^ 4) := hζ.pow.orderOf_pos
  have : NeZero (orderOf (ζ ^ 4)) := ⟨hm.ne'⟩
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hcentral : ∀ x, Ch x ∈ Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) := fun x => by
    refine hCh.mem_center hE (fun γ => ?_) x
    refine Skein.aeval_chebyshev_flatLift_mem_center o hE ?_ γ
    rw [← Units.val_pow_eq_pow_val, pow_two_mul_orderOf_pow_four hζ h4, Units.val_one]
  have : Nontrivial (SkeinAlgebra o ℂ ζ) := ⟨⟨_, _, DA.basis.ne_zero ⟨0, S.zero_std⟩⟩⟩
  obtain ⟨e, a, he, hrel, hce⟩ := Skein.exists_cubic_partners (fun i => DA.basis (c i)) δ (ζ : ℂ)
    honce htwice hcδ hcc
  set π := (finSumFinEquiv (m := g) (n := 2 * g + p - 3)).symm
  have hq : ∀ i, orderOf (ζ ^ 4) ≤
      orderOf (Sum.elim (fun _ => (ζ : ℂ) ^ 2) (fun _ => (ζ : ℂ) ^ 4) (π i)) := fun i => by
    rcases π i with _ | _ <;>
      simp only [Sum.elim_inl, Sum.elim_inr, ← Units.val_pow_eq_pow_val, orderOf_units, le_refl,
        orderOf_pow_four_le hζ]
  obtain ⟨hdom, hrk⟩ := hCh.rankOverCenter_eq_of_data hE hcomm hcentral DM DA hloops d hd hadd hmod
    (fun i => c (π i)) (fun i => hc _)
    (by rwa [Equiv.sum_comp π fun i => (c i : ι → ℕ)]) (fun i => e (π i)) (fun i => he _)
    (fun i => Sum.elim (fun _ => (ζ : ℂ) ^ 2) (fun _ => (ζ : ℂ) ^ 4) (π i)) (fun i => a (π i))
    (fun i => by rcases π i with _ | _ <;> simp) (fun _ => orderOf (ζ ^ 4)) hq (fun i => hrel _)
    (fun i j h => hce _ _ fun h' => h (π.injective h')) (fun i j => hcc _ _)
    (by
      rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, ← pow_add, hdim]
      congr 1
      omega)
  refine ⟨hdom, hrk.trans ?_⟩
  rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  congr 2
  omega

/-- **The dimension over the centre when four divides the order.** -/
theorem rankOverCenter_of_four_dvd {g p : ℕ} (hgp : 3 ≤ 2 * g + p) (hζ : IsOfFinOrder ζ)
    (h4 : 4 ∣ orderOf ζ)
    {Ch : SkeinAlgebra o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) →ₐ[ℂ] SkeinAlgebra o ℂ ζ}
    (hCh : IsChebyshevThreading (orderOf (ζ ^ 4)) Ch)
    [IsDomain (SkeinAlgebra o ℂ (-1))]
    (hcomm : ∀ x y : SkeinAlgebra o ℂ (-1), x * y = y * x)
    (DC : Data S ℂ (SkeinAlgebra o ℂ (-1)))
    (DM : Data S ℂ (SkeinAlgebra o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2))))
    (DA : Data S ℂ (SkeinAlgebra o ℂ ζ))
    {G : Type*} [AddCommGroup G] [Finite G] (h2 : ∀ x : G, 2 • x = 0) {cls : (ι → ℕ) →+ G}
    (hcard : ∃ P : Finset G, (∀ s : S.L, cls s ∈ P) ∧ P.card ≤ 2 ^ (2 * g))
    (hC : DC.IsGraded cls) (hA : DA.IsGraded cls)
    (T : SkeinAlgebra o ℂ (-1) →ₗ[ℂ] SkeinAlgebra o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)))
    (hT1 : T 1 = 1)
    (hTmul : ∀ x ∈ Data.degreeZero hC, ∀ y ∈ Data.degreeZero hC, T (x * y) = T x * T y)
    (hTb : ∀ s : (S.degreeZero cls).L, ∃ u : ℂ, u ≠ 0 ∧
      T (DC.basis ⟨(s : ι → ℕ), s.2.1⟩) = u • DM.basis ⟨(s : ι → ℕ), s.2.1⟩)
    (hcentral : ∀ s : (S.degreeZero cls).L,
      Ch (DM.basis ⟨(s : ι → ℕ), s.2.1⟩) ∈ Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ))
    (hloops : ∀ s : S.L, ∃ l : List S.L,
      (s : ι → ℕ) = (l.map fun t : S.L => (t : ι → ℕ)).sum ∧
      (∀ t ∈ l, 0 < S.weight t ∧ ∃ (γ : SimpleClosedCurve (𝓡 2) F) (a b : ℂ), a ≠ 0 ∧ b ≠ 0 ∧
        DM.basis t = a • γ.skein o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) ∧
          DA.basis t = b • γ.skein o ℂ ζ) ∧
      ∃ c : ℂ, c ≠ 0 ∧ DM.basis s = c • (l.map DM.basis).prod)
    (hdim : S.dim = 6 * g + 3 * p - 6) (d : Fin p → S.L)
    (hd : ∀ j, ∃ P : SimpleClosedCurve (𝓡 2) F, P.IsPeripheral ∧
      ∃ b : ℂ, DA.basis (d j) = b • P.skein o ℂ ζ)
    (hadd : ∀ s ∈ S.L, ∀ j, s + d j ∈ S.L)
    (hmod : ∀ r r' : Fin p → Fin (orderOf (ζ ^ 4)), ∀ a ∈ S.L, ∀ b ∈ S.L,
      ∑ j, (r j : ℕ) • (d j : ι → ℕ) + orderOf (ζ ^ 4) • a =
        ∑ j, (r' j : ℕ) • (d j : ι → ℕ) + orderOf (ζ ^ 4) • b → r = r')
    (c : Fin g ⊕ Fin (2 * g + p - 3) → S.L) (hc : ∀ i, (c i : ι → ℕ) ≠ 0)
    (hcsum : ∑ i, (c i : ι → ℕ) ∈ S.L)
    (δ : Fin g ⊕ Fin (2 * g + p - 3) → SkeinAlgebra o ℂ ζ)
    (honce : ∀ i, δ (.inl i) ≠ 0 ∧ ∃ a : ℂ,
      DA.basis (c (.inl i)) * DA.basis (c (.inl i)) * δ (.inl i) -
          ((ζ : ℂ) ^ 2 + ((ζ : ℂ) ^ 2)⁻¹) •
            (DA.basis (c (.inl i)) * δ (.inl i) * DA.basis (c (.inl i))) +
        δ (.inl i) * DA.basis (c (.inl i)) * DA.basis (c (.inl i)) = a • δ (.inl i))
    (htwice : ∀ i, ((ζ : ℂ) ^ 4 ≠ 1 →
        DA.basis (c (.inr i)) * δ (.inr i) ≠ δ (.inr i) * DA.basis (c (.inr i))) ∧
      ∃ a : ℂ, Commute (DA.basis (c (.inr i)))
        (DA.basis (c (.inr i)) * DA.basis (c (.inr i)) * δ (.inr i) -
            ((ζ : ℂ) ^ 4 + ((ζ : ℂ) ^ 4)⁻¹) •
              (DA.basis (c (.inr i)) * δ (.inr i) * DA.basis (c (.inr i))) +
          δ (.inr i) * DA.basis (c (.inr i)) * DA.basis (c (.inr i)) - a • δ (.inr i)))
    (hcδ : ∀ i j, i ≠ j → DA.basis (c i) * δ j = δ j * DA.basis (c i))
    (hcc : ∀ i j, DA.basis (c i) * DA.basis (c j) = DA.basis (c j) * DA.basis (c i)) :
    IsDomain (SkeinAlgebra o ℂ ζ) ∧ rankOverCenter (SkeinAlgebra o ℂ ζ) =
      ((2 ^ (2 * g) * orderOf (ζ ^ 4) ^ (6 * g + 2 * p - 6) : ℕ) : Cardinal) := by
  classical
  have hm : 0 < orderOf (ζ ^ 4) := hζ.pow.orderOf_pos
  have : NeZero (orderOf (ζ ^ 4)) := ⟨hm.ne'⟩
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have : Nontrivial (SkeinAlgebra o ℂ ζ) := ⟨⟨_, _, DA.basis.ne_zero ⟨0, S.zero_std⟩⟩⟩
  obtain ⟨e, a, he, hrel, hce⟩ := Skein.exists_cubic_partners (fun i => DA.basis (c i)) δ (ζ : ℂ)
    honce htwice hcδ hcc
  set π := (finSumFinEquiv (m := g) (n := 2 * g + p - 3)).symm
  set n : Fin g ⊕ Fin (2 * g + p - 3) → ℕ :=
    Sum.elim (fun _ => 2 * orderOf (ζ ^ 4)) fun _ => orderOf (ζ ^ 4) with hndef
  have hq : ∀ i, n i ≤ orderOf (Sum.elim (fun _ => (ζ : ℂ) ^ 2) (fun _ => (ζ : ℂ) ^ 4) i) := by
    rintro (_ | _) <;>
      simp only [hndef, Sum.elim_inl, Sum.elim_inr, ← Units.val_pow_eq_pow_val, orderOf_units,
        le_refl, orderOf_sq_of_four_dvd hζ h4]
  have hprod : ∏ i, n (π i) = 2 ^ g * orderOf (ζ ^ 4) ^ (3 * g + p - 3) := by
    rw [Equiv.prod_comp π n, Fintype.prod_sum_type]
    simp only [hndef, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, Fintype.card_fin,
      mul_pow, mul_assoc, ← pow_add]
    congr 2
    omega
  set R := Fintype.piFinset fun _ : Fin p => range (orderOf (ζ ^ 4)) with hRdef
  have hR : R.Nonempty := ⟨0, Fintype.mem_piFinset.2 fun _ => mem_range.2 hm⟩
  have hR' : ∀ r ∈ R, ∀ r' ∈ R, ∀ a ∈ S.L, ∀ b ∈ S.L, cls a = 0 → cls b = 0 →
      ∑ j, r j • (d j : ι → ℕ) + orderOf (ζ ^ 4) • a =
        ∑ j, r' j • (d j : ι → ℕ) + orderOf (ζ ^ 4) • b → r = r' :=
    fun r hr r' hr' a ha b hb _ _ h => funext fun j => congrArg Fin.val (congrFun
      (hmod (fun j => ⟨r j, mem_range.1 (Fintype.mem_piFinset.1 hr j)⟩)
        (fun j => ⟨r' j, mem_range.1 (Fintype.mem_piFinset.1 hr' j)⟩) a ha b hb h) j)
  obtain ⟨P, hP, hcard⟩ := hcard
  obtain ⟨hdom, hrk⟩ := hCh.rankOverCenter_eq_of_graded_data hE hcomm DC DM DA h2 hC hA T hT1 hTmul
    hTb hcentral hloops d hd hadd R hR hR'
    (fun i => c (π i)) (fun i => hc _)
    (by rwa [Equiv.sum_comp π fun i => (c i : ι → ℕ)]) (fun i => e (π i)) (fun i => he _)
    (fun i => Sum.elim (fun _ => (ζ : ℂ) ^ 2) (fun _ => (ζ : ℂ) ^ 4) (π i)) (fun i => a (π i))
    (fun i => by rcases π i with _ | _ <;> simp) (fun i => n (π i)) (fun i => hq _)
    (fun i => hrel _) (fun i j h => hce _ _ fun h' => h (π.injective h')) (fun i j => hcc _ _)
    P hP
    (by
      rw [hprod, hRdef, Fintype.card_piFinset_const, card_range, hdim]
      refine (Nat.mul_le_mul_right _ hcard).trans (le_of_eq ?_)
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_left_comm, ← pow_add]
      congr 2 <;> omega)
  refine ⟨hdom, hrk.trans ?_⟩
  rw [hprod, mul_pow, ← pow_mul, ← pow_mul]
  congr 3 <;> omega

omit [T2Space F] in
/-- **The dimension formula from data of a surface.** On a surface of genus `g` with `p` punctures
and negative Euler characteristic the centre is a domain and the dimension over it is as stated,
given data at every parameter, peripheral members, loops with partners, and, when four divides
the order, parities and a transfer from `-1` of their part of class zero. -/
theorem rankOverCenter_of_isPuncturedClosedSurface {g p : ℕ} (hneg : (2 : ℤ) - 2 * g - p < 0)
    (hF : IsPuncturedClosedSurface g p F) (hζ : IsOfFinOrder ζ)
    (D : ∀ ε : ℂˣ, Data S ℂ (SkeinAlgebra o ℂ ε))
    (hloops : ∀ ε : ℂˣ, ∀ s : S.L, ∃ l : List S.L,
      (s : ι → ℕ) = (l.map fun t : S.L => (t : ι → ℕ)).sum ∧
      (∀ t ∈ l, 0 < S.weight t ∧ ∃ (γ : SimpleClosedCurve (𝓡 2) F) (a b : ℂ), a ≠ 0 ∧ b ≠ 0 ∧
        (D ε).basis t = a • γ.skein o ℂ ε ∧ (D ζ).basis t = b • γ.skein o ℂ ζ) ∧
      ∃ c : ℂ, c ≠ 0 ∧ (D ε).basis s = c • (l.map (D ε).basis).prod)
    (d : Fin p → S.L)
    (hd : ∀ j, ∃ P : SimpleClosedCurve (𝓡 2) F, P.IsPeripheral ∧
      ∃ b : ℂ, (D ζ).basis (d j) = b • P.skein o ℂ ζ)
    (hadd : ∀ s ∈ S.L, ∀ j, s + d j ∈ S.L)
    (hmod : ∀ r r' : Fin p → Fin (orderOf (ζ ^ 4)), ∀ a ∈ S.L, ∀ b ∈ S.L,
      ∑ j, (r j : ℕ) • (d j : ι → ℕ) + orderOf (ζ ^ 4) • a =
        ∑ j, (r' j : ℕ) • (d j : ι → ℕ) + orderOf (ζ ^ 4) • b → r = r')
    {G : Type*} [AddCommGroup G] [Finite G] (h2 : ∀ x : G, 2 • x = 0) {cls : (ι → ℕ) →+ G}
    (hcard : ∃ P : Finset G, (∀ s : S.L, cls s ∈ P) ∧ P.card ≤ 2 ^ (2 * g))
    (hgr : ∀ ε, (D ε).IsGraded cls)
    (hquarter : 4 ∣ orderOf ζ →
      (∃ T : SkeinAlgebra o ℂ (-1) →ₗ[ℂ] SkeinAlgebra o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)),
        T 1 = 1 ∧
        (∀ x ∈ Data.degreeZero (hgr (-1)), ∀ y ∈ Data.degreeZero (hgr (-1)),
          T (x * y) = T x * T y) ∧
        ∀ s : (S.degreeZero cls).L, ∃ u : ℂ, u ≠ 0 ∧
          T ((D (-1)).basis ⟨(s : ι → ℕ), s.2.1⟩) =
            u • (D (ζ ^ (orderOf (ζ ^ 4) ^ 2))).basis ⟨(s : ι → ℕ), s.2.1⟩) ∧
      ∀ (Ch : SkeinAlgebra o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) →ₐ[ℂ] SkeinAlgebra o ℂ ζ),
        IsChebyshevThreading (orderOf (ζ ^ 4)) Ch → ∀ s : (S.degreeZero cls).L,
          Ch ((D (ζ ^ (orderOf (ζ ^ 4) ^ 2))).basis ⟨(s : ι → ℕ), s.2.1⟩) ∈
            Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ))
    (c : Fin g ⊕ Fin (2 * g + p - 3) → S.L) (hc : ∀ i, (c i : ι → ℕ) ≠ 0)
    (hcsum : ∑ i, (c i : ι → ℕ) ∈ S.L)
    (δ : Fin g ⊕ Fin (2 * g + p - 3) → SkeinAlgebra o ℂ ζ)
    (honce : ∀ i, δ (.inl i) ≠ 0 ∧ ∃ a : ℂ,
      (D ζ).basis (c (.inl i)) * (D ζ).basis (c (.inl i)) * δ (.inl i) -
          ((ζ : ℂ) ^ 2 + ((ζ : ℂ) ^ 2)⁻¹) •
            ((D ζ).basis (c (.inl i)) * δ (.inl i) * (D ζ).basis (c (.inl i))) +
        δ (.inl i) * (D ζ).basis (c (.inl i)) * (D ζ).basis (c (.inl i)) = a • δ (.inl i))
    (htwice : ∀ i, ((ζ : ℂ) ^ 4 ≠ 1 →
        (D ζ).basis (c (.inr i)) * δ (.inr i) ≠ δ (.inr i) * (D ζ).basis (c (.inr i))) ∧
      ∃ a : ℂ, Commute ((D ζ).basis (c (.inr i)))
        ((D ζ).basis (c (.inr i)) * (D ζ).basis (c (.inr i)) * δ (.inr i) -
            ((ζ : ℂ) ^ 4 + ((ζ : ℂ) ^ 4)⁻¹) •
              ((D ζ).basis (c (.inr i)) * δ (.inr i) * (D ζ).basis (c (.inr i))) +
          δ (.inr i) * (D ζ).basis (c (.inr i)) * (D ζ).basis (c (.inr i)) - a • δ (.inr i)))
    (hcδ : ∀ i j, i ≠ j → (D ζ).basis (c i) * δ j = δ j * (D ζ).basis (c i))
    (hcc : ∀ i j, (D ζ).basis (c i) * (D ζ).basis (c j) = (D ζ).basis (c j) * (D ζ).basis (c i)) :
    IsDomain (Subring.center (SkeinAlgebra o ℂ ζ)) ∧
    (¬4 ∣ orderOf ζ → rankOverCenter (SkeinAlgebra o ℂ ζ) =
        ((orderOf (ζ ^ 4) ^ (6 * g + 2 * p - 6) : ℕ) : Cardinal)) ∧
      (4 ∣ orderOf ζ → rankOverCenter (SkeinAlgebra o ℂ ζ) =
        ((2 ^ (2 * g) * orderOf (ζ ^ 4) ^ (6 * g + 2 * p - 6) : ℕ) : Cardinal)) := by
  have hfin := hF.isFiniteTypeSurface
  have := hfin.t2Space
  have := hF.connectedSpace
  have hgp : 3 ≤ 2 * g + p := by omega
  have hdim := (D (-1)).dim_eq_of_isPuncturedClosedSurface hF hneg hfin (Or.inr rfl)
  obtain ⟨Ch, hCh⟩ := SkeinAlgebra.exists_isChebyshevThreading o hζ
  suffices IsDomain (SkeinAlgebra o ℂ ζ) ∧ (¬4 ∣ orderOf ζ → rankOverCenter (SkeinAlgebra o ℂ ζ) =
      ((orderOf (ζ ^ 4) ^ (6 * g + 2 * p - 6) : ℕ) : Cardinal)) ∧
      (4 ∣ orderOf ζ → rankOverCenter (SkeinAlgebra o ℂ ζ) =
        ((2 ^ (2 * g) * orderOf (ζ ^ 4) ^ (6 * g + 2 * p - 6) : ℕ) : Cardinal)) by
    obtain ⟨hdom, hrk⟩ := this
    exact ⟨inferInstance, hrk⟩
  by_cases h4 : 4 ∣ orderOf ζ
  · have := hfin.isDomain_skeinAlgebra_neg_one o
    obtain ⟨⟨T, hT1, hTmul, hTb⟩, hcentral⟩ := hquarter h4
    obtain ⟨hdom, hrk⟩ := rankOverCenter_of_four_dvd hgp hζ h4 hCh
      (mul_comm_of_eq_one_or_neg_one hfin.1 (Or.inr rfl)) (D (-1)) _ (D ζ) h2 hcard (hgr _) (hgr _)
      T hT1 hTmul hTb (hcentral Ch hCh) (hloops _) hdim d hd hadd hmod c hc hcsum δ honce htwice
      hcδ hcc
    exact ⟨hdom, fun h => absurd h4 h, fun _ => hrk⟩
  · have hε := pow_sq_orderOf_pow_four_eq_or hζ h4
    have := hfin.isDomain_skeinAlgebra_of_eq_one_or_neg_one o hε
    obtain ⟨hdom, hrk⟩ := rankOverCenter_of_not_four_dvd hgp hζ h4 hCh
      (mul_comm_of_eq_one_or_neg_one hfin.1 hε) _ (D ζ) (hloops _) hdim d hd hadd hmod c hc hcsum δ
      honce htwice hcδ hcc
    exact ⟨hdom, fun _ => hrk, fun h => absurd h h4⟩

end SkeinAlgebra

end Canon

end
