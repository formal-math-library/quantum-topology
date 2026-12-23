/-
Tests for the generators `α^{ij}` of the stated skein algebra of the bigon.
-/
import Canon.Skein.BigonGenerator
import Canon.Skein.BigonParallelArcs
import Canon.Skein.StatedAlgebra
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.QuantumGroup.OqSL2.Basic
import Canon.Lemmas.Skein.BigonBasis
import Canon.Lemmas.Skein.BigonCoproduct
import Canon.Lemmas.Skein.BigonCoproductOrder
import Canon.Lemmas.Skein.BigonCoproductTheorem
import Canon.Lemmas.Skein.BigonCounitLaw
import Canon.Lemmas.Skein.BigonIso

/-!
# Tests for the generators `α^{ij}` of the stated skein algebra of the bigon

* The arc: it contains the segment `[0, 1] × {0}` at the height `0`, its diagram in the strip is
  this segment, its ends are the points of the band over the two boundary lines, the end over the
  left line has the state `i` and no other, the end over the right line has the state `j` and no
  other; the tangle determines the two states.
* Links with the library: the tangle is the tangle of one arc of `Skein.Bigon.arcs.tangle`, for
  both height orders, and of `Skein.Bigon.parallelArcs.tangle`; the element `α^{ij}` is
  `Skein.Bigon.arcs R r ![i] ![j]` and `Skein.Bigon.parallelArcs R r ![i] ![j]`, and the element
  of `n` parallel arcs is the product of the generators of its arcs, the top arc first.
* The four generators: they are elements of the two geometric bases; there is exactly one algebra
  isomorphism onto `O_{q²}(SL(2))`, `q² = r⁴`, that sends `α^{++}`, `α^{+-}`, `α^{-+}`, `α^{--}`
  to `a`, `b`, `c`, `d`; they satisfy the seven relations of these generators and generate the
  algebra; the coproduct of the bigon is the coproduct of the entries of a quantum matrix on
  them, `Δ α^{st} = α^{s+} ⊗ α^{+t} + α^{s-} ⊗ α^{-t}`, and a counit has the values `δ_{ij}`.
* What fails: over a non-trivial ring the four generators are pairwise distinct, none is zero
  and none is the unit; the coproduct of `α^{+-}` is not the sum with the factors exchanged.
-/

namespace Skein

namespace BigonGeneratorTest

open scoped Manifold ContDiff TensorProduct

open Set Bigon

/-! ### The arc -/

/-- The arc contains the segment `[0, 1] × {0}` of the strip at the height `0`. -/
theorem segment_subset_band (x : Icc (0 : ℝ) 1) : ((x, (0 : ℝ)), (0 : ℝ)) ∈ alpha.band := by
  refine ⟨rfl, ?_⟩
  show |(0 : ℝ)| ≤ 1 / 4
  rw [abs_zero]
  norm_num

/-- The diagram of the arc, its projection to the strip, is the segment `[0, 1] × {0}`: one
segment from the line over `0` to the line over `1`, with no crossing. -/
theorem fst_image_band : Prod.fst '' alpha.band = {p : Icc (0 : ℝ) 1 × ℝ | p.2 = 0} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq.1
  · intro hp
    refine ⟨(p, 0), ⟨hp, ?_⟩, rfl⟩
    show |(0 : ℝ)| ≤ 1 / 4
    rw [abs_zero]
    norm_num

/-- The band is vertical: with a point it contains the points over the same point of the strip
at the heights between `-1 / 4` and `1 / 4`, and no other. -/
theorem mem_band_iff_of_mem {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hq : q ∈ alpha.band) (h : ℝ) :
    (q.1, h) ∈ alpha.band ↔ -(1 / 4) ≤ h ∧ h ≤ 1 / 4 :=
  ⟨fun hh => abs_le.1 hh.2, fun hh => ⟨hq.1, abs_le.2 hh⟩⟩

/-- The end of the arc over the point `(0, 0)` of the left boundary line has the state `i`. -/
theorem left_end_mem_ends (i j : ℤˣ) :
    (((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), (0 : ℝ)), (0 : ℝ)) ∈
      alpha.ends i j i := by
  refine ⟨rfl, ?_, Or.inl ⟨rfl, rfl⟩⟩
  show |(0 : ℝ)| ≤ 1 / 4
  rw [abs_zero]
  norm_num

/-- The end of the arc over the point `(1, 0)` of the right boundary line has the state `j`. -/
theorem right_end_mem_ends (i j : ℤˣ) :
    (((⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), (0 : ℝ)), (0 : ℝ)) ∈
      alpha.ends i j j := by
  refine ⟨rfl, ?_, Or.inr ⟨rfl, rfl⟩⟩
  show |(0 : ℝ)| ≤ 1 / 4
  rw [abs_zero]
  norm_num

/-- A point of the band over the left boundary line is an end with the state `i` and with no
other state. -/
theorem mem_ends_left_iff (i j l : ℤˣ) {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hq : q ∈ alpha.band)
    (h0 : (q.1.1 : ℝ) = 0) : q ∈ alpha.ends i j l ↔ i = l := by
  constructor
  · rintro ⟨-, -, ⟨-, h⟩ | ⟨h1, -⟩⟩
    · exact h
    · rw [h0] at h1
      exact absurd h1 zero_ne_one
  · intro h
    exact ⟨hq.1, hq.2, Or.inl ⟨h0, h⟩⟩

/-- A point of the band over the right boundary line is an end with the state `j` and with no
other state. -/
theorem mem_ends_right_iff (i j l : ℤˣ) {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hq : q ∈ alpha.band)
    (h1 : (q.1.1 : ℝ) = 1) : q ∈ alpha.ends i j l ↔ j = l := by
  constructor
  · rintro ⟨-, -, ⟨h0, -⟩ | ⟨-, h⟩⟩
    · rw [h1] at h0
      exact absurd h0 one_ne_zero
    · exact h
  · intro h
    exact ⟨hq.1, hq.2, Or.inr ⟨h1, h⟩⟩

/-- The ends of the arc are the points of the band over the two boundary lines of the strip, so
the arc runs from the left boundary arc to the right one. -/
theorem iUnion_ends (i j : ℤˣ) :
    ⋃ l, alpha.ends i j l = {q ∈ alpha.band | (q.1.1 : ℝ) = 0 ∨ (q.1.1 : ℝ) = 1} := by
  ext q
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨l, h1, h2, ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact ⟨⟨h1, h2⟩, Or.inl h⟩
    · exact ⟨⟨h1, h2⟩, Or.inr h⟩
  · rintro ⟨hq, h | h⟩
    · exact ⟨i, hq.1, hq.2, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨j, hq.1, hq.2, Or.inr ⟨h, rfl⟩⟩

/-- The tangle determines its two states: the four tangles are pairwise distinct. -/
theorem tangle_inj (i j i' j' : ℤˣ) :
    alpha.tangle i j = alpha.tangle i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro h
    have he : alpha.ends i j = alpha.ends i' j' := congrArg (fun T => T.1.2) h
    have hb := segment_subset_band
    constructor
    · have h1 := left_end_mem_ends i j
      rw [he] at h1
      exact ((mem_ends_left_iff i' j' i (hb _) rfl).1 h1).symm
    · have h1 := right_end_mem_ends i j
      rw [he] at h1
      exact ((mem_ends_right_iff i' j' j (hb _) rfl).1 h1).symm
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ### Links with the library -/

/-- The points of the tangle of one arc of the library, for both height orders. -/
theorem mem_arcs_one_bands (ε s t : ℤˣ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (arcs.tangle ε ![s] ![t]).1.1 ↔ q.1.2 = 0 ∧ |q.2| ≤ 1 / 4 := by
  rw [Bigon.mem_arcs_bands]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    simpa using And.intro hk h
  · rintro ⟨hk, h⟩
    exact ⟨0, by simpa using hk, by simpa using h⟩

/-- The ends of the tangle of one arc of the library, for both height orders. -/
theorem mem_arcs_one_ends (ε s t l : ℤˣ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (arcs.tangle ε ![s] ![t]).1.2 l ↔ q.1.2 = 0 ∧ |q.2| ≤ 1 / 4 ∧
      ((q.1.1 : ℝ) = 0 ∧ s = l ∨ (q.1.1 : ℝ) = 1 ∧ t = l) := by
  rw [Bigon.mem_arcs_ends]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, Matrix.cons_val_zero] at hk h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨hk, h3, Or.inl ⟨h2, h1⟩⟩
    · exact ⟨hk, h3, Or.inr ⟨h2, h1⟩⟩
  · rintro ⟨hk, h, h'⟩
    refine ⟨0, by simpa using hk, ?_⟩
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, Matrix.cons_val_zero]
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, h⟩
    · exact Or.inr ⟨h2, h1, h⟩

/-- Link with the library: the tangle of the arc is the tangle of one arc of
`Skein.Bigon.arcs.tangle`, whatever the height order on the left edge. -/
theorem tangle_eq_arcs (ε i j : ℤˣ) : alpha.tangle i j = arcs.tangle ε ![i] ![j] := by
  apply Subtype.ext
  apply Prod.ext
  · ext q
    exact (mem_arcs_one_bands ε i j q).symm
  · funext l
    ext q
    exact (mem_arcs_one_ends ε i j l q).symm

/-- Link with the library: the tangle of the arc is the tangle of one arc of
`Skein.Bigon.parallelArcs.tangle`. -/
theorem tangle_eq_parallelArcs (i j : ℤˣ) : alpha.tangle i j = parallelArcs.tangle ![i] ![j] := by
  rw [tangle_eq_arcs 1]
  exact (Subtype.ext (Prod.ext (arcs_tangle_one_bands ![i] ![j]).symm
    (arcs_tangle_one_ends ![i] ![j] _ fun l q => by
      simp only [parallelArcs.tangle, parallelArcs.ends, mem_ofPred_eq]
      exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        or_congr (and_congr_left fun _ => Disc.map_mem_left_iff q.1)
          (and_congr_left fun _ => Disc.map_mem_right_iff q.1)).symm)).symm

section Elements

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- Link with the library: `α^{ij}` is the element `Skein.Bigon.arcs R r ![i] ![j]` of one
arc. -/
theorem alpha_eq_arcs (i j : ℤˣ) : alpha R r i j = arcs R r ![i] ![j] := by
  show StatedSkein.mk orientation R r (alpha.tangle i j) =
    StatedSkein.mk orientation R r (arcs.tangle 1 ![i] ![j])
  rw [tangle_eq_arcs 1]

/-- Link with the library: `α^{ij}` is the element `Skein.Bigon.parallelArcs R r ![i] ![j]` of
one arc. -/
theorem alpha_eq_parallelArcs (i j : ℤˣ) : alpha R r i j = parallelArcs R r ![i] ![j] := by
  show StatedSkein.mk orientation R r (alpha.tangle i j) =
    StatedSkein.mk orientation R r (parallelArcs.tangle ![i] ![j])
  rw [tangle_eq_parallelArcs]

/-- The class does not depend on the height order: `α^{ij}` is the class of the tangle of one arc
with either height order on the left edge. -/
theorem alpha_eq_mk_arcs (ε i j : ℤˣ) :
    alpha R r i j = StatedSkein.mk orientation R r (arcs.tangle ε ![i] ![j]) := by
  show StatedSkein.mk orientation R r (alpha.tangle i j) = _
  rw [tangle_eq_arcs ε]

/-- The element of `n` parallel arcs is the product of the generators of its arcs, the top arc
first. -/
theorem arcs_eq_prod_alpha {n : ℕ} (η μ : Fin n → ℤˣ) :
    arcs R r η μ = (List.ofFn fun k => alpha R r (η k) (μ k)).reverse.prod := by
  induction n with
  | zero =>
    have h0 : arcs R r η μ = 1 := by
      show StatedSkein.mk orientation R r (arcs.tangle 1 η μ) = 1
      rw [Bigon.arcs_zero, StatedSkein.one_def]
    rw [h0]
    simp
  | succ n ih =>
    have h : arcs R r η μ = arcs R r ![η (Fin.last n)] ![μ (Fin.last n)] *
        arcs R r (fun k => η k.castSucc) fun k => μ k.castSucc :=
      Bigon.mk_arcs_one_succ R r η μ
    rw [h, ih, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.prod_cons, alpha_eq_arcs]

/-- Example: two parallel arcs, `α_{(i₀, i₁), (j₀, j₁)} = α^{i₁ j₁} α^{i₀ j₀}`, the upper arc
first. -/
theorem arcs_pair_eq_mul (i₀ i₁ j₀ j₁ : ℤˣ) :
    arcs R r ![i₀, i₁] ![j₀, j₁] = alpha R r i₁ j₁ * alpha R r i₀ j₀ := by
  rw [arcs_eq_prod_alpha]
  simp

/-- The four generators are elements of the canonical basis and of the positively ordered
basis. -/
theorem alpha_mem_basis (i j : ℤˣ) :
    alpha R r i j ∈ canonicalBasis R r ∧ alpha R r i j ∈ positiveBasis R r := by
  have h : ∀ ε : ℤˣ, alpha R r i j ∈ StatedSkein.mk orientation R r ''
      {T | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Antitone η ∧ Monotone μ ∧ T = arcs.tangle ε η μ} := by
    intro ε
    rw [alpha_eq_mk_arcs R r ε]
    exact Bigon.mk_arcs_mem_basis R r ε (fun i j _ => by rw [Subsingleton.elim i j])
      (fun i j _ => by rw [Subsingleton.elim i j])
  exact ⟨Bigon.canonicalBasis_eq_image R r ▸ h 1, h (-1)⟩

/-! ### The four generators and the quantum coordinate ring -/

/-- **The isomorphism onto `O_{q²}(SL(2))`.**  Over every commutative ring and for every unit
`r` there is exactly one algebra isomorphism of the stated skein algebra of the bigon onto
`O_{q²}(SL(2))`, `q² = r⁴`, that sends `α^{++}`, `α^{+-}`, `α^{-+}`, `α^{--}` to the generators
`a`, `b`, `c`, `d`. -/
theorem existsUnique_algEquiv_alpha :
    ∃! ψ : StatedSkein orientation R r ≃ₐ[R] QuantumGroup.OqSL2 R (r ^ 4),
      ψ (alpha R r 1 1) = QuantumGroup.OqSL2.a ∧ ψ (alpha R r 1 (-1)) = QuantumGroup.OqSL2.b ∧
        ψ (alpha R r (-1) 1) = QuantumGroup.OqSL2.c ∧
        ψ (alpha R r (-1) (-1)) = QuantumGroup.OqSL2.d := by
  simp only [alpha_eq_arcs]
  obtain ⟨ψ, hψ⟩ := Bigon.exists_algEquiv_oqSL2 R r
  exact ⟨ψ, hψ, fun χ hχ => Bigon.algEquiv_eq_of_mk_arcs_single R r χ hχ ψ hψ⟩

/-- **The relations of the generators.**  The four generators satisfy the seven relations of the
generators of `O_{q²}(SL(2))`, with `q² = r⁴`: `α^{-+} α^{++} = q² α^{++} α^{-+}`,
`α^{--} α^{+-} = q² α^{+-} α^{--}`, `α^{+-} α^{++} = q² α^{++} α^{+-}`,
`α^{--} α^{-+} = q² α^{-+} α^{--}`, `α^{+-} α^{-+} = α^{-+} α^{+-}`,
`α^{++} α^{--} - q⁻² α^{+-} α^{-+} = 1` and `α^{--} α^{++} - q² α^{-+} α^{+-} = 1`. -/
theorem alpha_relations :
    alpha R r (-1) 1 * alpha R r 1 1 = (r ^ 4 : Rˣ) • (alpha R r 1 1 * alpha R r (-1) 1) ∧
      alpha R r (-1) (-1) * alpha R r 1 (-1) =
        (r ^ 4 : Rˣ) • (alpha R r 1 (-1) * alpha R r (-1) (-1)) ∧
      alpha R r 1 (-1) * alpha R r 1 1 = (r ^ 4 : Rˣ) • (alpha R r 1 1 * alpha R r 1 (-1)) ∧
      alpha R r (-1) (-1) * alpha R r (-1) 1 =
        (r ^ 4 : Rˣ) • (alpha R r (-1) 1 * alpha R r (-1) (-1)) ∧
      alpha R r 1 (-1) * alpha R r (-1) 1 = alpha R r (-1) 1 * alpha R r 1 (-1) ∧
      alpha R r 1 1 * alpha R r (-1) (-1) -
        (r ^ 4 : Rˣ)⁻¹ • (alpha R r 1 (-1) * alpha R r (-1) 1) = 1 ∧
      alpha R r (-1) (-1) * alpha R r 1 1 -
        (r ^ 4 : Rˣ) • (alpha R r (-1) 1 * alpha R r 1 (-1)) = 1 := by
  obtain ⟨ψ, ⟨ha, hb, hc, hd⟩, -⟩ := existsUnique_algEquiv_alpha R r
  refine ⟨ψ.injective ?_, ψ.injective ?_, ψ.injective ?_, ψ.injective ?_, ψ.injective ?_,
    ψ.injective ?_, ψ.injective ?_⟩
  · rw [Units.smul_def, map_mul, map_smul, map_mul, ha, hc, ← Units.smul_def]
    exact QuantumGroup.OqSL2.c_mul_a
  · rw [Units.smul_def, map_mul, map_smul, map_mul, hb, hd, ← Units.smul_def]
    exact QuantumGroup.OqSL2.d_mul_b
  · rw [Units.smul_def, map_mul, map_smul, map_mul, ha, hb, ← Units.smul_def]
    exact QuantumGroup.OqSL2.b_mul_a
  · rw [Units.smul_def, map_mul, map_smul, map_mul, hc, hd, ← Units.smul_def]
    exact QuantumGroup.OqSL2.d_mul_c
  · rw [map_mul, map_mul, hb, hc]
    exact QuantumGroup.OqSL2.b_mul_c
  · rw [Units.smul_def, map_sub, map_mul, map_smul, map_mul, ha, hb, hc, hd, map_one,
      ← Units.smul_def]
    exact QuantumGroup.OqSL2.a_mul_d_sub
  · rw [Units.smul_def, map_sub, map_mul, map_smul, map_mul, ha, hb, hc, hd, map_one,
      ← Units.smul_def]
    exact QuantumGroup.OqSL2.d_mul_a_sub

/-- **The four generators generate the stated skein algebra of the bigon.** -/
theorem adjoin_alpha_eq_top :
    Algebra.adjoin R (Set.range fun p : ℤˣ × ℤˣ => alpha R r p.1 p.2) = ⊤ := by
  simp only [alpha_eq_arcs]
  obtain ⟨ψ, hψ⟩ := Bigon.exists_algEquiv_oqSL2 R r
  exact Bigon.adjoin_mk_arcs_single_eq_top R r ψ hψ

/-- **The coproduct of a generator.**  The coproduct of the bigon, the splitting homomorphism for
the cut along its middle line, is the coproduct of the entries of a quantum matrix on the
generators: `Δ α^{st} = α^{s+} ⊗ α^{+t} + α^{s-} ⊗ α^{-t}`, the left half in the first factor. -/
theorem coproduct_alpha
    (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
    (hΔ : IsCoproduct R r Δ) (s t : ℤˣ) :
    Δ (alpha R r s t) =
      PiTensorProduct.tprod R ![alpha R r s 1, alpha R r 1 t] +
        PiTensorProduct.tprod R ![alpha R r s (-1), alpha R r (-1) t] := by
  simp only [alpha_eq_arcs]
  exact Bigon.triangularDecomposition_mk_arcs_single R r Δ hΔ s t

/-- A coproduct exists, so the test `coproduct_alpha` supposes nothing. -/
theorem exists_isCoproduct :
    ∃ Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r,
      IsCoproduct R r Δ :=
  Bigon.exists_isCoproduct R r

/-- **The counit on the generators.**  There is an algebra homomorphism from the stated skein
algebra of the bigon to the ground ring with the value `1` on `α^{++}` and `α^{--}` and the value
`0` on `α^{+-}` and `α^{-+}`. -/
theorem exists_counit_alpha :
    ∃ ε : StatedSkein orientation R r →ₐ[R] R,
      ∀ i j : ℤˣ, ε (alpha R r i j) = if i = j then 1 else 0 := by
  obtain ⟨ψ, hψ⟩ := Bigon.exists_algEquiv_oqSL2 R r
  refine ⟨QuantumGroup.OqSL2.counit.comp
    (ψ : StatedSkein orientation R r →ₐ[R] QuantumGroup.OqSL2 R (r ^ 4)), fun i j => ?_⟩
  rw [alpha_eq_arcs]
  have h := Bigon.counit_arcs R r ψ hψ ![i] ![j]
  have hij : (![i] : Fin 1 → ℤˣ) = ![j] ↔ i = j :=
    ⟨fun h => by simpa using congrFun h 0, fun h => by rw [h]⟩
  simp only [hij] at h
  exact h

/-! ### What fails -/

/-- An isomorphism onto `O_{q²}(SL(2))` that sends the generators to `a`, `b`, `c`, `d` sends
them to four different vectors of the basis of the monomials `c ^ l a ^ m b ^ n` and
`c ^ l d ^ (m + 1) b ^ n`. -/
theorem algEquiv_alpha_eq_monomialBasis
    (ψ : StatedSkein orientation R r ≃ₐ[R] QuantumGroup.OqSL2 R (r ^ 4))
    (hψ : ψ (alpha R r 1 1) = QuantumGroup.OqSL2.a ∧ ψ (alpha R r 1 (-1)) = QuantumGroup.OqSL2.b ∧
      ψ (alpha R r (-1) 1) = QuantumGroup.OqSL2.c ∧
      ψ (alpha R r (-1) (-1)) = QuantumGroup.OqSL2.d) (i j : ℤˣ) :
    ψ (alpha R r i j) = QuantumGroup.OqSL2.monomialBasis R (r ^ 4)
      (if i = 1 then (if j = 1 then Sum.inl (0, 1, 0) else Sum.inl (0, 0, 1))
        else if j = 1 then Sum.inl (1, 0, 0) else Sum.inr (0, 0, 0)) := by
  obtain ⟨ha, hb, hc, hd⟩ := hψ
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or i with rfl | rfl <;> rcases Int.units_eq_one_or j with rfl | rfl
  · rw [if_pos rfl, if_pos rfl, QuantumGroup.OqSL2.monomialBasis_inl, ha]
    simp
  · rw [if_pos rfl, if_neg hne, QuantumGroup.OqSL2.monomialBasis_inl, hb]
    simp
  · rw [if_neg hne, if_pos rfl, QuantumGroup.OqSL2.monomialBasis_inl, hc]
    simp
  · rw [if_neg hne, if_neg hne, QuantumGroup.OqSL2.monomialBasis_inr, hd]
    simp

/-- **The four generators are pairwise distinct** over a non-trivial ring: `α^{ij} = α^{i'j'}`
only if `i = i'` and `j = j'`. -/
theorem alpha_injective [Nontrivial R] (i j i' j' : ℤˣ) :
    alpha R r i j = alpha R r i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro h
    obtain ⟨ψ, hψ, -⟩ := existsUnique_algEquiv_alpha R r
    have h2 := congrArg ψ h
    rw [algEquiv_alpha_eq_monomialBasis R r ψ hψ, algEquiv_alpha_eq_monomialBasis R r ψ hψ] at h2
    have h3 := (QuantumGroup.OqSL2.monomialBasis R (r ^ 4)).injective h2
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or i with rfl | rfl <;>
      rcases Int.units_eq_one_or j with rfl | rfl <;>
      rcases Int.units_eq_one_or i' with rfl | rfl <;>
      rcases Int.units_eq_one_or j' with rfl | rfl <;>
      first
        | exact ⟨rfl, rfl⟩
        | (exfalso; simp [hne] at h3)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- What fails: `α^{+-}` is not `α^{-+}`, the two states of the arc cannot be exchanged. -/
theorem alpha_pos_neg_ne_alpha_neg_pos [Nontrivial R] :
    alpha R r 1 (-1) ≠ alpha R r (-1) 1 := fun h =>
  absurd ((alpha_injective R r 1 (-1) (-1) 1).1 h).1 (by decide)

/-- What fails: over a non-trivial ring no generator is zero. -/
theorem alpha_ne_zero [Nontrivial R] (i j : ℤˣ) : alpha R r i j ≠ 0 := by
  intro h
  obtain ⟨ψ, hψ, -⟩ := existsUnique_algEquiv_alpha R r
  have h2 := congrArg ψ h
  rw [algEquiv_alpha_eq_monomialBasis R r ψ hψ, map_zero] at h2
  exact (QuantumGroup.OqSL2.monomialBasis R (r ^ 4)).ne_zero _ h2

/-- What fails: over a non-trivial ring no generator is the unit, the class of the empty
diagram. -/
theorem alpha_ne_one [Nontrivial R] (i j : ℤˣ) : alpha R r i j ≠ 1 := by
  intro h
  obtain ⟨ψ, hψ, -⟩ := existsUnique_algEquiv_alpha R r
  have h2 := congrArg ψ h
  have h1 : (1 : QuantumGroup.OqSL2 R (r ^ 4)) =
      QuantumGroup.OqSL2.monomialBasis R (r ^ 4) (Sum.inl (0, 0, 0)) := by
    rw [QuantumGroup.OqSL2.monomialBasis_inl]
    simp
  rw [algEquiv_alpha_eq_monomialBasis R r ψ hψ, map_one, h1] at h2
  have h3 := (QuantumGroup.OqSL2.monomialBasis R (r ^ 4)).injective h2
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or i with rfl | rfl <;> rcases Int.units_eq_one_or j with rfl | rfl <;>
    simp [hne] at h3

/-- What fails: the left half is the first factor of the coproduct.  Over a non-trivial ring
the coproduct does not send `α^{+-}` to `α^{+-} ⊗ α^{++} + α^{--} ⊗ α^{+-}`, the value of the
opposite coproduct. -/
theorem coproduct_alpha_ne_swap [Nontrivial R]
    (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
    (hΔ : IsCoproduct R r Δ) :
    Δ (alpha R r 1 (-1)) ≠
      PiTensorProduct.tprod R ![alpha R r 1 (-1), alpha R r 1 1] +
        PiTensorProduct.tprod R ![alpha R r (-1) (-1), alpha R r 1 (-1)] := by
  simp only [alpha_eq_arcs]
  obtain ⟨ψ, hψ⟩ := Bigon.exists_algEquiv_oqSL2 R r
  exact Bigon.triangularDecomposition_mk_arcs_single_ne_swap R r ψ hψ Δ hΔ

end Elements

end BigonGeneratorTest

end Skein
