/-
Tests of `TangleB.FT.stableShortCircuitClosure`, the closure map of the stable pure braid group,
and of the closures with their blackboard framing beneath it,
`TangleB.FT.framedStableShortCircuitClosure`: the map agrees with the short-circuit closure on
the pure braids on `(2k + 1)m` strands and is the only map that does; the unit closes to the
trivial string link; on the pure braids on `m` strands products become composites; a pure braid
on the last `m` of `3m` strands closes to itself, so every column lies on the way of the string link; with one
component the full twist of the first two of three strands closes to the trivial long knot; with
two components the full twist of the first two of six strands closes to two strands linked once,
which is not trivial; with no component the only value is the empty tangle; composites of values
are values; with two components every linking number is attained; no column beyond the first can
be left out.
-/
import Canon.Tangle.StableShortCircuit
import Canon.Tangle.ShortCircuit.Sanity
import Canon.Lemmas.Tangle.ColouredBraidShift
import Canon.Lemmas.Tangle.ShortCircuitStack

namespace TangleB.StableShortCircuitSanity

open CategoryTheory MonoidalCategory Braid Braid.BraidGroup

/-! ### Agreement with the short-circuit closures -/

/-- The closure map agrees with the short-circuit closure `S_k` on the pure braids on
`(2k + 1)m` strands. -/
theorem framedStableShortCircuitClosure_of (m k : ℕ) (β : ↥(PureBraidGroup ((2 * k + 1) * m))) :
    FT.framedStableShortCircuitClosure m (StablePureBraidGroup.of m k β) =
      FT.framedShortCircuitClosure m k β :=
  rfl

/-- The closure map is the only map on the stable pure braid group that agrees with every
short-circuit closure `S_k`. -/
theorem eq_framedStableShortCircuitClosure (m : ℕ)
    (F : StablePureBraidGroup m →
      (FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true)))
    (hF : ∀ (k : ℕ) (β : ↥(PureBraidGroup ((2 * k + 1) * m))),
      F (StablePureBraidGroup.of m k β) = FT.framedShortCircuitClosure m k β) :
    F = FT.framedStableShortCircuitClosure m := by
  funext x
  obtain ⟨k, β, rfl⟩ := StablePureBraidGroup.exists_of_eq x
  exact hF k β

/-- The closure map does not see the straight strands that the stabilization adds: a pure braid
on `(2k + 1)m` strands with `2m` straight strands added after its last strand, as an element of
the stable pure braid group, closes to the short-circuit closure of the braid. -/
theorem framedStableShortCircuitClosure_of_stabilization (m k : ℕ)
    (β : ↥(PureBraidGroup ((2 * k + 1) * m))) :
    FT.framedStableShortCircuitClosure m
        (StablePureBraidGroup.of m (k + 1) (PureBraidGroup.stabilization m k β)) =
      FT.framedShortCircuitClosure m k β :=
  ShortCircuitSanity.framedShortCircuitClosure_stabilization m k β

/-! ### The unit and products -/

/-- The unit of the stable pure braid group closes to the trivial string link. -/
theorem framedStableShortCircuitClosure_one (m : ℕ) :
    FT.framedStableShortCircuitClosure m 1 = 𝟙 (FT.of (List.replicate m true)) := by
  rw [← map_one (StablePureBraidGroup.of m 0)]
  exact ShortCircuitSanity.framedShortCircuitClosure_one m 0

/-- On the pure braids on `m` strands the closure map turns products into composites of string
links, the left factor on top. -/
theorem framedStableShortCircuitClosure_of_zero_mul (m : ℕ)
    (β γ : ↥(PureBraidGroup ((2 * 0 + 1) * m))) :
    FT.framedStableShortCircuitClosure m
        (StablePureBraidGroup.of m 0 β * StablePureBraidGroup.of m 0 γ) =
      FT.framedStableShortCircuitClosure m (StablePureBraidGroup.of m 0 γ) ≫
        FT.framedStableShortCircuitClosure m (StablePureBraidGroup.of m 0 β) := by
  rw [← map_mul]
  exact ShortCircuitSanity.framedShortCircuitClosure_zero_mul m β γ

/-! ### One component: kinks -/

/-- One component. The element of the stable pure braid group given by the full twist `σ₀²` of
the first two of three strands closes to a strand with two kinks: the inverse of the twist of
the category of framed tangles, taken twice, the straight ribbon with two full left-handed
turns. -/
theorem framedStableShortCircuitClosure_of_σ_zero_sq (β : ↥(PureBraidGroup ((2 * 1 + 1) * 1)))
    (hβ : β.1 = σ ⟨0, by norm_num⟩ ^ 2) :
    FT.framedStableShortCircuitClosure 1 (StablePureBraidGroup.of 1 1 β) =
      FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true]) :=
  ShortCircuitSanity.framedShortCircuitClosure_σ_zero_sq β hβ

/-- The closure map is not constant: the element given by the full twist `σ₀²` of the first two
of three strands does not close to the closure of the unit. -/
theorem framedStableShortCircuitClosure_of_σ_zero_sq_ne_one
    (β : ↥(PureBraidGroup ((2 * 1 + 1) * 1)))
    (hβ : β.1 = σ ⟨0, by norm_num⟩ ^ 2) :
    FT.framedStableShortCircuitClosure 1 (StablePureBraidGroup.of 1 1 β) ≠
      FT.framedStableShortCircuitClosure 1 1 := by
  rw [framedStableShortCircuitClosure_one, ← ShortCircuitSanity.framedShortCircuitClosure_one 1 1]
  exact ShortCircuitSanity.framedShortCircuitClosure_σ_zero_sq_ne_one β hβ

/-- The closure map is not injective: two different elements of the stable pure braid group for
one component have the same closure. -/
theorem exists_ne_framedStableShortCircuitClosure_eq :
    ∃ x y : StablePureBraidGroup 1, x ≠ y ∧
      FT.framedStableShortCircuitClosure 1 x = FT.framedStableShortCircuitClosure 1 y := by
  obtain ⟨β, γ, -, -, hne, h⟩ := ShortCircuitSanity.exists_ne_framedShortCircuitClosure_eq
  exact ⟨StablePureBraidGroup.of 1 1 β, StablePureBraidGroup.of 1 1 γ,
    fun hxy => hne (StablePureBraidGroup.of_injective 1 1 hxy), h⟩


/-! ### The last column -/

/-- The bends lead from the first column through the odd ones, run backwards, to the last one. A
pure braid on `m` strands performed on the last `m` of `3m` strands, with `2m` straight strands
before it, closes to the braid itself drawn on `m` strands directed downwards, exactly as the
braid with the `2m` straight strands after it does. A map that only looks at the strands of the
first column, or forgets the arcs, does not have this value. -/
theorem framedStableShortCircuitClosure_of_shift (m : ℕ)
    (b : ↥(PureBraidGroup m)) :
    FT.framedStableShortCircuitClosure m (StablePureBraidGroup.of m 1
        (⟨shiftHom (2 * m) (by omega) b.1, shiftHom_mem_pureBraidGroup _ _ b.2⟩ :
          ↥(PureBraidGroup ((2 * 1 + 1) * m)))) =
      FT.colouredBraid (List.replicate m true) List.length_replicate b := by
  rw [framedStableShortCircuitClosure_of, FT.framedShortCircuitClosure_eq]
  let X : List Bool := List.replicate m true
  let Y : List Bool := ((FT.of X)ᘁ : FT)
  have hY : Y.length = m := (FT.length_rightDual X).trans List.length_replicate
  have hYX : (Y ++ X).length = 2 * m := by
    rw [List.length_append, hY, List.length_replicate]; omega
  have hXYX : (X ++ (Y ++ X)).length = (2 * 1 + 1) * m := by
    rw [List.length_append, hYX, List.length_replicate]; omega
  have h1 := FT.colouredBraid_shiftHom Y X List.length_replicate hYX (by omega) b
  have h2 := FT.colouredBraid_shiftHom X (Y ++ X) hYX hXYX
    (by rw [List.length_replicate]; omega)
    ⟨shiftHom Y.length (by omega) b.1, shiftHom_mem_pureBraidGroup _ _ b.2⟩
  rw [h1] at h2
  have e : (⟨shiftHom (2 * m) (by omega) b.1, shiftHom_mem_pureBraidGroup _ _ b.2⟩ :
      ↥(PureBraidGroup ((2 * 1 + 1) * m))) =
      ⟨shiftHom X.length (by rw [List.length_replicate]; omega)
        (shiftHom Y.length (by omega : Y.length + m ≤ 2 * m) b.1),
        shiftHom_mem_pureBraidGroup _ _ (shiftHom_mem_pureBraidGroup _ _ b.2)⟩ :=
    Subtype.ext (by
      show shiftHom (2 * m) _ b.1 = shiftHom X.length _ (shiftHom Y.length _ b.1)
      rw [shiftHom_shiftHom]
      congr 2
      rw [List.length_replicate, hY]; omega)
  rw [e]
  exact (congrArg (fun f => Pivotal.zigzagCups (FT.of X) (FT.of X)ᘁ 1 ≫ f ≫
      Pivotal.zigzagCaps (FT.of X) (FT.of X)ᘁ 1) h2).trans
    (Pivotal.zigzagCups_one_comp_whiskerLeft_comp_zigzagCaps_one (FT.of X) (FT.of X)ᘁ
      ((FT.of X)ᘁ ◁ FT.colouredBraid X List.length_replicate b)
      (FT.colouredBraid X List.length_replicate b) rfl)


/-! ### Two components, and none -/

/-- Two components. The full twist `σ₀²` of the first two of six strands, which is the full
twist of two strands with four straight strands added, closes to the string link in which the
two components are linked once: the braiding of two strands directed downwards, taken twice.
It is not the trivial string link. -/
theorem framedStableShortCircuitClosure_of_two_one_σ_zero_sq :
    FT.framedStableShortCircuitClosure 2
        (StablePureBraidGroup.of 2 1 (⟨σ 0 ^ 2, PureBraidGroup.σ_sq_mem 0⟩ :
          ↥(PureBraidGroup ((2 * 1 + 1) * 2)))) =
        (β_ (FT.of [true]) (FT.of [true])).hom ≫ (β_ (FT.of [true]) (FT.of [true])).hom ∧
      FT.framedStableShortCircuitClosure 2
        (StablePureBraidGroup.of 2 1 (⟨σ 0 ^ 2, PureBraidGroup.σ_sq_mem 0⟩ :
          ↥(PureBraidGroup ((2 * 1 + 1) * 2)))) ≠ 𝟙 (FT.of [true, true]) := by
  have h : StablePureBraidGroup.of 2 1 (⟨σ 0 ^ 2, PureBraidGroup.σ_sq_mem 0⟩ :
      ↥(PureBraidGroup ((2 * 1 + 1) * 2))) =
      StablePureBraidGroup.of 2 0 (⟨σ 0 ^ 2, PureBraidGroup.σ_sq_mem 0⟩ :
        ↥(PureBraidGroup ((2 * 0 + 1) * 2))) :=
    StablePureBraidGroup.of_stabilization 2 0 ⟨σ 0 ^ 2, PureBraidGroup.σ_sq_mem 0⟩
  rw [h]
  exact ⟨ShortCircuitSanity.framedShortCircuitClosure_zero_σ_sq _ rfl,
    ShortCircuitSanity.framedShortCircuitClosure_zero_σ_sq_ne_id _ rfl⟩

/-- No component: the stable pure braid group is trivial and the only value of the closure map
is the empty tangle. -/
theorem framedStableShortCircuitClosure_zero (x : StablePureBraidGroup 0) :
    FT.framedStableShortCircuitClosure 0 x = 𝟙 (FT.of []) := by
  rw [StablePureBraidGroup.subsingleton_zero.elim x 1]
  exact framedStableShortCircuitClosure_one 0

/-! ### The string link -/

/-- The closure map is `S_k` on the pure braids on `(2k + 1)m` strands. -/
theorem stableShortCircuitClosure_of (m k : ℕ) (β : ↥(PureBraidGroup ((2 * k + 1) * m))) :
    FT.stableShortCircuitClosure m (StablePureBraidGroup.of m k β) =
      FT.shortCircuitClosure m k β :=
  Subtype.ext (congrArg FT.unframe (framedStableShortCircuitClosure_of m k β))

/-- It is the only map on the stable pure braid group that is `S_k` for every `k`. -/
theorem eq_stableShortCircuitClosure (m : ℕ) (F : StablePureBraidGroup m → FT.stringLinks m)
    (hF : ∀ (k : ℕ) (β : ↥(PureBraidGroup ((2 * k + 1) * m))),
      F (StablePureBraidGroup.of m k β) = FT.shortCircuitClosure m k β) :
    F = FT.stableShortCircuitClosure m := by
  funext x
  obtain ⟨k, β, rfl⟩ := StablePureBraidGroup.exists_of_eq x
  exact (hF k β).trans (stableShortCircuitClosure_of m k β).symm

/-- The unit of the stable pure braid group closes to the trivial string link. -/
theorem stableShortCircuitClosure_one (m : ℕ) :
    (FT.stableShortCircuitClosure m 1).1 = FT.unframe (𝟙 (FT.of (List.replicate m true))) :=
  congrArg FT.unframe (framedStableShortCircuitClosure_one m)

/-- One component: the element given by the full twist `σ₀²` of the first two of three strands
closes to the trivial long knot, as the unit does. -/
theorem stableShortCircuitClosure_of_σ_zero_sq (β : ↥(PureBraidGroup ((2 * 1 + 1) * 1)))
    (hβ : β.1 = σ ⟨0, by norm_num⟩ ^ 2) :
    FT.stableShortCircuitClosure 1 (StablePureBraidGroup.of 1 1 β) =
      FT.stableShortCircuitClosure 1 1 :=
  (stableShortCircuitClosure_of 1 1 β).trans
    (Subtype.ext ((ShortCircuitSanity.shortCircuitClosure_σ_zero_sq β hβ).trans
      (stableShortCircuitClosure_one 1).symm))

/-- Two components: the element given by the full twist of the first two of six strands closes to
the two strands linked once, in the direction of the full twist. -/
theorem stableShortCircuitClosure_of_two_one_σ_zero_sq :
    (FT.stableShortCircuitClosure 2
        (StablePureBraidGroup.of 2 1 (⟨σ 0 ^ 2, PureBraidGroup.σ_sq_mem 0⟩ :
          ↥(PureBraidGroup ((2 * 1 + 1) * 2))))).1 =
      FT.unframe (m := 2)
        ((β_ (FT.of [true]) (FT.of [true])).hom ≫ (β_ (FT.of [true]) (FT.of [true])).hom) :=
  congrArg FT.unframe framedStableShortCircuitClosure_of_two_one_σ_zero_sq.1

/-- Two components: the element given by the full twist of the first two of six strands closes
to two strands linked once, which is not the closure of the unit. -/
theorem stableShortCircuitClosure_of_two_one_σ_zero_sq_ne_one :
    FT.stableShortCircuitClosure 2
        (StablePureBraidGroup.of 2 1 (⟨σ 0 ^ 2, PureBraidGroup.σ_sq_mem 0⟩ :
          ↥(PureBraidGroup ((2 * 1 + 1) * 2)))) ≠
      FT.stableShortCircuitClosure 2 1 := by
  intro h
  obtain ⟨a, ha⟩ := FT.unframe_eq_unframe_iff.1 (congrArg Subtype.val h)
  have h' := congrArg FT.linkingScalar ha
  rw [FT.linkingScalar_comp_strandTwists,
    framedStableShortCircuitClosure_of_two_one_σ_zero_sq.1, FT.linkingScalar_braiding_sq,
    framedStableShortCircuitClosure_one] at h'
  exact absurd (h'.trans FT.linkingScalar_id) (by norm_num)

/-- Two components: the full twist of the last two of six strands is linked once after closing, so
its string link is that of the full twist of the first two strands and is not trivial, although
its first four strands are straight. -/
theorem stableShortCircuitClosure_of_two_one_σ_four_sq
    (b : ↥(PureBraidGroup 2)) (hb : b.1 = σ 0 ^ 2) :
    FT.linkingScalar (FT.framedStableShortCircuitClosure 2 (StablePureBraidGroup.of 2 1
        (⟨shiftHom 4 (by norm_num) b.1, shiftHom_mem_pureBraidGroup _ _ b.2⟩ :
          ↥(PureBraidGroup ((2 * 1 + 1) * 2))))) = 2 ∧
      FT.stableShortCircuitClosure 2 (StablePureBraidGroup.of 2 1
        (⟨shiftHom 4 (by norm_num) b.1, shiftHom_mem_pureBraidGroup _ _ b.2⟩ :
          ↥(PureBraidGroup ((2 * 1 + 1) * 2)))) ≠ FT.stableShortCircuitClosure 2 1 := by
  have h1 := (congrArg FT.linkingScalar (framedStableShortCircuitClosure_of_shift 2 b)).trans
    (show FT.linkingScalar (FT.colouredBraid (n := 2) [true, true] rfl b) = 2 by
      obtain ⟨b, hmem⟩ := b
      subst hb
      exact FT.linkingScalar_colouredBraid_σ_zero_sq (n := 2) rfl 0 rfl hmem)
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨a, ha⟩ := FT.unframe_eq_unframe_iff.1 (congrArg Subtype.val h)
  have h' := congrArg FT.linkingScalar ha
  rw [FT.linkingScalar_comp_strandTwists, framedStableShortCircuitClosure_one] at h'
  exact absurd (h1.symm.trans (h'.trans FT.linkingScalar_id)) (by norm_num)


/-- No component: the empty tangle is the only value. -/
theorem stableShortCircuitClosure_zero (x : StablePureBraidGroup 0) :
    (FT.stableShortCircuitClosure 0 x).1 = FT.unframe (m := 0) (𝟙 (FT.of [])) :=
  congrArg FT.unframe (framedStableShortCircuitClosure_zero x)

/-! ### The values -/

/-- The values are closed under composition of string links: with the trivial string link they
form a submonoid. -/
theorem comp_mem_range_framedStableShortCircuitClosure (m : ℕ) (x y : StablePureBraidGroup m) :
    ∃ z : StablePureBraidGroup m, FT.framedStableShortCircuitClosure m z =
      FT.framedStableShortCircuitClosure m y ≫ FT.framedStableShortCircuitClosure m x :=
  FT.exists_framedStableShortCircuitClosure_comp m x y

/-- Two components: every linking number is attained, as the scalars `2 ^ n` of the values at
the powers of the full twist of two strands show. -/
theorem linkingScalar_framedStableShortCircuitClosure_of_σ_sq_pow (n : ℕ) :
    FT.linkingScalar (FT.framedStableShortCircuitClosure 2
        (StablePureBraidGroup.of 2 0
          ((⟨σ ⟨0, by norm_num⟩ ^ 2, PureBraidGroup.σ_sq_mem _⟩ :
            ↥(PureBraidGroup ((2 * 0 + 1) * 2))) ^ n))) = 2 ^ n := by
  have hl : [true, true].length = (2 * 0 + 1) * 2 := rfl
  have h : ∀ γ : ↥(PureBraidGroup ((2 * 0 + 1) * 2)),
      FT.framedStableShortCircuitClosure 2 (StablePureBraidGroup.of 2 0 γ) =
        FT.colouredBraid [true, true] hl γ := fun γ =>
    (Category.id_comp _).trans (Category.comp_id _)
  induction n with
  | zero =>
    rw [pow_zero, map_one, framedStableShortCircuitClosure_one, pow_zero]
    exact FT.linkingScalar_id
  | succ n ih =>
    rw [h] at ih
    rw [h, pow_succ, FT.linkingScalar_colouredBraid_mul hl, ih,
      FT.linkingScalar_colouredBraid_σ_zero_sq hl ⟨0, by norm_num⟩ rfl, pow_succ]

/-- One component: the first column alone gives only the straight strand, the whole map more. A
single `S_k` is not the whole map, nor can the strands of the later columns be left out. -/
theorem exists_notMem_range_of_zero :
    ∃ x : StablePureBraidGroup 1, FT.framedStableShortCircuitClosure 1 x ∉
      Set.range fun β : ↥(PureBraidGroup ((2 * 0 + 1) * 1)) =>
        FT.framedStableShortCircuitClosure 1 (StablePureBraidGroup.of 1 0 β) := by
  refine ⟨StablePureBraidGroup.of 1 1 ⟨σ ⟨0, by norm_num⟩ ^ 2, PureBraidGroup.σ_sq_mem _⟩, ?_⟩
  rintro ⟨β, hβ⟩
  have : Subsingleton (BraidGroup ((2 * 0 + 1) * 1)) := BraidGroup.subsingleton_of_le_one le_rfl
  rw [Subsingleton.elim β 1] at hβ
  simp only [map_one] at hβ
  exact framedStableShortCircuitClosure_of_σ_zero_sq_ne_one _ rfl hβ.symm

end TangleB.StableShortCircuitSanity
