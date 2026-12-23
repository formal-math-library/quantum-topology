import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalCount
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ColouringCount

/-!
# The multiplicity of the vacuum in rows of petals

At level `2 m + 1` the colours below `m` of either parity stand for the even colours. Summed over
the colourings of a row of `g` petals, the multiplicity of the colour zero in the row is given by
the Verlinde sum, so it is the number of even colourings of a trivalent graph of genus `g`.

## Main results

* `Canon.EvenFusion.sum_petalMultiplicity`
* `Canon.EmbeddedTrivalentGraph.card_evenColourings_eq_sum_petalMultiplicity`
-/

noncomputable section

open Finset
open Canon.TL (truncatedCG petalMultiplicity)

namespace Canon.EvenFusion

/-- The even colour, halved, that a colour at level `2 m + 1` stands for. -/
def halfColour (m c : ℕ) : ℕ := if c % 2 = 0 then c / 2 else m - 1 - c / 2

/-- An admissible triple of halved even colours, as a number. -/
def evenTriple (K : Type*) [Field K] (m a b c : ℕ) : K :=
  if c ≤ a + b ∧ a ≤ b + c ∧ b ≤ a + c ∧ a + b + c < 2 * m then 1 else 0

variable {K : Type*} [Field K] {q : K} {m : ℕ}

/-- With an even colour the truncated rule is the rule of the halved colours. -/
theorem truncatedCG_eq_evenTriple {d a e : ℕ} (hd : d < 2 * m) (ha : a < 2 * m) (he : e < 2 * m)
    (hd2 : d % 2 = 0) :
    ((truncatedCG (2 * m - 1) d a e : ℕ) : K) =
      if a % 2 = e % 2 then evenTriple K m (d / 2) (halfColour m a) (halfColour m e) else 0 := by
  unfold truncatedCG evenTriple halfColour
  rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one e with h2 | h2 <;>
    simp only [h1, h2, Nat.zero_ne_one, Nat.one_ne_zero, if_true, if_false, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  all_goals first
    | exact if_neg fun h => by omega
    | exact if_congr (by omega) rfl rfl

/-- A sum over the colours of a given parity is a sum over the halved colours. -/
theorem sum_parity (hm : 0 < m) (r : ℕ) (f : ℕ → K) :
    ∑ c : Fin (2 * m - 1 + 1), (if r % 2 = (c : ℕ) % 2 then f (halfColour m c) else 0) =
      ∑ l ∈ range m, f l := by
  rw [Fin.sum_univ_eq_sum_range fun c => if r % 2 = c % 2 then f (halfColour m c) else 0,
    show 2 * m - 1 + 1 = 2 * m by omega, sum_range_two_mul]
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr
  · refine sum_congr rfl fun l _ => ?_
    simp [hr, halfColour]
  · rw [← sum_range_reflect f m]
    refine sum_congr rfl fun l _ => ?_
    simp [hr, halfColour, show (2 * l + 1) / 2 = l by omega]

/-- A sum over the colours below `m` is a sum over all halved colours. -/
theorem sum_halfColour (f : ℕ → K) : ∑ a : Fin m, f (halfColour m a) = ∑ l ∈ range m, f l := by
  have hlt : ∀ a : Fin m, halfColour m a < m := fun a => by
    unfold halfColour; split_ifs <;> omega
  have hinj : Function.Injective fun a : Fin m => (⟨halfColour m a, hlt a⟩ : Fin m) := by
    intro a b h
    have h' : halfColour m a = halfColour m b := congrArg Fin.val h
    unfold halfColour at h'
    refine Fin.ext ?_
    split_ifs at h' <;> omega
  rw [← Fin.sum_univ_eq_sum_range f m]
  exact (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)).sum_comp fun l : Fin m => f l

/-- The colours of odd parity do not occur in a row of petals. -/
theorem petalMultiplicity_eq_zero_of_odd {k : ℕ} : ∀ {g : ℕ} (a : Fin g → ℕ) {c : ℕ},
    c % 2 = 1 → petalMultiplicity k a c = 0
  | 0, _, c, hc => if_neg (by omega)
  | g + 1, a, c, hc => sum_eq_zero fun e _ => by
    rw [sum_mul]
    refine sum_eq_zero fun d _ => ?_
    rcases Nat.mod_two_eq_zero_or_one (d : ℕ) with hd | hd
    · unfold truncatedCG
      split_ifs <;> omega
    · simp [petalMultiplicity_eq_zero_of_odd _ hd]

variable (hq : IsPrimitiveRoot q (2 * m + 1)) (hN : ((2 * m + 1 : ℕ) : K) ≠ 0)
include hq hN

/-- An admissible triple through the Verlinde formula. -/
theorem evenTriple_eq {a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) :
    evenTriple K m a b c = (-((2 * m + 1 : ℕ) : K))⁻¹ *
      ∑ l ∈ range m, kernel q a l * kernel q b l * kernel q c l / kernel q 0 l := by
  rw [sum_kernel_mul_mul_div hq ha hb hc, ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.2 hN),
    one_mul, evenTriple]

/-- Both ends of a petal, summed over its colour. -/
theorem sum_evenTriple_mul {d c : ℕ} (hd : d < m) (hc : c < m) :
    ∑ a ∈ range m, ∑ e ∈ range m, evenTriple K m d a e * evenTriple K m e a c =
      ∑ l ∈ range m, kernel q d l * kernel q c l / kernel q 0 l ^ 2 := by
  set P := -((2 * m + 1 : ℕ) : K) with hP
  have hPne : P ≠ 0 := neg_ne_zero.2 hN
  calc _ = ∑ a ∈ range m, ∑ e ∈ range m, (P⁻¹ * P⁻¹) * ∑ l ∈ range m, ∑ l' ∈ range m,
        (kernel q d l / kernel q 0 l * (kernel q c l' / kernel q 0 l')) *
          ((kernel q a l * kernel q a l') * (kernel q e l * kernel q e l')) := by
        refine sum_congr rfl fun a ha => sum_congr rfl fun e he => ?_
        rw [evenTriple_eq hq hN hd (mem_range.1 ha) (mem_range.1 he),
          evenTriple_eq hq hN (mem_range.1 he) (mem_range.1 ha) hc, mul_mul_mul_comm, sum_mul_sum]
        refine congrArg _ (sum_congr rfl fun l _ => sum_congr rfl fun l' _ => ?_)
        ring
    _ = (P⁻¹ * P⁻¹) * ∑ l ∈ range m, ∑ l' ∈ range m,
        (kernel q d l / kernel q 0 l * (kernel q c l' / kernel q 0 l')) *
          ((∑ a ∈ range m, kernel q a l * kernel q a l') *
            ∑ e ∈ range m, kernel q e l * kernel q e l') := by
        simp only [← mul_sum]
        congr 1
        rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
        refine sum_congr rfl fun l' _ => ?_
        rw [sum_mul_sum]
        simp only [mul_sum]
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun l hl => ?_
        rw [sum_eq_single l (fun l' hl' hne => by
            rw [sum_kernel_mul hq (mem_range.1 hl) (mem_range.1 hl'), if_neg hne.symm, zero_mul,
              mul_zero]) (fun h => absurd hl h),
          sum_kernel_mul hq (mem_range.1 hl) (mem_range.1 hl), if_pos rfl, ← hP]
        field_simp

/-- The multiplicities in rows of petals, summed over their colourings, by the Verlinde sum. -/
theorem sum_petalMultiplicity : ∀ {g γ : ℕ}, γ < m →
    (∑ a : Fin g → Fin m,
      (petalMultiplicity (2 * m - 1) (fun j => (a j : ℕ)) (2 * γ) : K)) =
      (-((2 * m + 1 : ℕ) : K))⁻¹ * ∑ l ∈ range m, kernel q γ l * kernel q 0 l *
        (-((2 * m + 1 : ℕ) : K) / kernel q 0 l ^ 2) ^ g
  | 0, γ, hγ => by
    simp only [Fintype.sum_unique, petalMultiplicity, pow_zero, mul_one]
    have h := sum_kernel_mul hq hγ (show 0 < m by omega)
    simp only [kernel_comm q _ γ, kernel_comm q _ 0] at h
    rw [h]
    rcases eq_or_ne γ 0 with rfl | hγ0
    · rw [if_pos (by simp), if_pos rfl, inv_mul_cancel₀ (neg_ne_zero.2 hN)]; simp
    · rw [if_neg (by omega), if_neg hγ0]; simp
  | g + 1, γ, hγ => by
    set P := -((2 * m + 1 : ℕ) : K) with hP
    have hPne : P ≠ 0 := neg_ne_zero.2 hN
    have step : ∀ a : Fin m, ∀ b : Fin g → Fin m,
        (petalMultiplicity (2 * m - 1) (fun j => (Fin.snoc (α := fun _ => Fin m) b a j : Fin m).val)
            (2 * γ) : K) =
          ∑ d ∈ range m, (petalMultiplicity (2 * m - 1) (fun j => (b j : ℕ)) (2 * d) : K) *
            ∑ e ∈ range m, evenTriple K m d (halfColour m a) e *
              evenTriple K m e (halfColour m a) γ := by
      intro a b
      simp only [petalMultiplicity, Fin.snoc_castSucc, Fin.snoc_last]
      push_cast
      simp only [sum_mul]
      rw [sum_comm, Fin.sum_univ_eq_sum_range fun d => ∑ e : Fin (2 * m - 1 + 1),
        ((petalMultiplicity (2 * m - 1) (fun j => (b j : ℕ)) d : ℕ) : K) *
          (truncatedCG (2 * m - 1) d a e : K) * (truncatedCG (2 * m - 1) e a (2 * γ) : K),
        show range (2 * m - 1 + 1) = range (2 * m) from congrArg range (by omega),
        sum_range_two_mul]
      refine sum_congr rfl fun d hd => ?_
      have hd' := mem_range.1 hd
      rw [petalMultiplicity_eq_zero_of_odd _ (show (2 * d + 1) % 2 = 1 by omega)]
      simp only [Nat.cast_zero, zero_mul, sum_const_zero, add_zero]
      rw [← sum_parity (show 0 < m by omega) (a : ℕ) fun e =>
        evenTriple K m d (halfColour m a) e * evenTriple K m e (halfColour m a) γ, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      have he : (e : ℕ) < 2 * m := by omega
      have hswap : truncatedCG (2 * m - 1) e a (2 * γ) = truncatedCG (2 * m - 1) (2 * γ) a e := by
        unfold truncatedCG; split_ifs <;> omega
      rw [hswap, truncatedCG_eq_evenTriple (by omega) (by omega) he (by omega),
        truncatedCG_eq_evenTriple (by omega) (by omega) he (by omega),
        show 2 * d / 2 = d by omega, show 2 * γ / 2 = γ by omega]
      have hsymm : evenTriple K m γ (halfColour m a) (halfColour m e) =
          evenTriple K m (halfColour m e) (halfColour m a) γ := if_congr (by omega) rfl rfl
      split_ifs with h
      · rw [hsymm, mul_assoc]
      · simp
    rw [← (Fin.snocEquiv fun _ => Fin m).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, step]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    simp only [← sum_mul]
    rw [sum_congr rfl fun d hd => by
      rw [sum_petalMultiplicity (g := g) (mem_range.1 hd), ← mul_sum,
        sum_halfColour fun x => ∑ e ∈ range m, evenTriple K m d x e * evenTriple K m e x γ,
        sum_evenTriple_mul hq hN (mem_range.1 hd) hγ]]
    rw [← hP]
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l hl => ?_
    have hl' := mem_range.1 hl
    rw [sum_comm, sum_eq_single l]
    · rw [sum_congr rfl fun x _ => show _ = (kernel q x l * kernel q x l) *
          (P⁻¹ * (kernel q 0 l * (P / kernel q 0 l ^ 2) ^ g) *
            (kernel q γ l / kernel q 0 l ^ 2)) by ring,
        ← sum_mul, sum_kernel_mul hq hl' hl', if_pos rfl, ← hP]
      have := kernel_zero_ne hq hl'
      rw [pow_succ (P / kernel q 0 l ^ 2) g]
      field_simp
    · intro l₂ hl₂ hne
      rw [sum_congr rfl fun x _ => show _ = (kernel q x l * kernel q x l₂) *
          (P⁻¹ * (kernel q 0 l₂ * (P / kernel q 0 l₂ ^ 2) ^ g) *
            (kernel q γ l / kernel q 0 l ^ 2)) by ring,
        ← sum_mul, sum_kernel_mul hq hl' (mem_range.1 hl₂), if_neg hne.symm, zero_mul]
    · exact fun h => absurd hl h

end Canon.EvenFusion

namespace Canon.EmbeddedTrivalentGraph

open EvenFusion

variable {X : Type*} [TopologicalSpace X] (Γ : EmbeddedTrivalentGraph X)

/-- A connected trivalent graph of genus `g` has as many even colourings as the multiplicities of
the vacuum in rows of `g` petals add up to. -/
theorem card_evenColourings_eq_sum_petalMultiplicity {g m : ℕ} (hm : 1 ≤ m) (hg : 2 ≤ g)
    (hcirc : ∀ e, Γ.ends e ≠ none) (hconn : Γ.IsVertexConnected)
    (hV : Γ.numVertices = 2 * g - 2) (hE : Γ.numEdges = 3 * g - 3) :
    Nat.card {σ : Fin Γ.numEdges → ℕ // Γ.IsEvenAdmissibleColouring (2 * m + 1) σ} =
      ∑ a : Fin g → Fin m, petalMultiplicity (2 * m - 1) (fun j => (a j : ℕ)) 0 := by
  have hq := Complex.isPrimitiveRoot_exp (2 * m + 1) (by omega)
  have hN : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine Nat.cast_injective (R := ℂ) ?_
  rw [Γ.card_evenColourings hm hq hcirc hconn (by omega) hN, hE, hV, Nat.cast_sum,
    sum_petalMultiplicity (γ := 0) hq hN (by omega), mul_sum, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have h0 := kernel_zero_ne hq (mem_range.1 hl)
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  rw [show 2 * (h + 1) - 2 = h + h by omega, show 3 * (h + 1) - 3 = h + h + h by omega]
  set P := -((2 * m + 1 : ℕ) : ℂ)
  have hP : P ≠ 0 := neg_ne_zero.2 hN
  simp only [pow_add, div_pow, mul_inv, mul_pow, inv_pow, pow_one]
  field_simp
  ring

end Canon.EmbeddedTrivalentGraph

end
