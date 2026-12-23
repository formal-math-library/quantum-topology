/-
Tests of `TangleB.FT.shortCircuitClosure`, the short-circuit closure of pure braids, and of the
closed braid with its blackboard framing beneath it, `TangleB.FT.framedShortCircuitClosure`.

The string link: the trivial braid closes to the trivial string link; adding `2m` straight
strands changes nothing; for `k = 0` it is the braid itself; with one component the two kinks of
the full twist of two strands joined by an arc close to the trivial long knot, so that different
braids have the same closure; with two components the full twist closes to two strands linked
once, which is not the trivial string link. Among the tangles up to framing, straight strands
are a string link; a round ring and the crossing of two strands are not.

The closed braid with its framing: for `k = 0` it is the image of the braid under the braid group
representation; with one component and one bend, the full twist of the two strands that the
lower arc joins, and that of the two strands that the upper arc joins, are the straight ribbon
with two full left-handed turns, and the first next to the lower arc with the second on top of
it, next to the upper arc, is the ribbon with four left-handed turns.
-/
import Canon.Tangle.ShortCircuit
import Canon.Tangle.FramedRibbon.Sanity
import Canon.Lemmas.Tangle.ColouredBraidKink
import Canon.Lemmas.Tangle.ColouredBraidRep
import Canon.Lemmas.Tangle.ShortCircuitClosure
import Canon.Lemmas.Tangle.LinkingScalar
import Canon.Lemmas.Braid.Serpentine

namespace TangleB.ShortCircuitSanity

open CategoryTheory MonoidalCategory Braid.BraidGroup

/-! ### The trivial braid -/

/-- The short-circuit closure of the trivial braid is the trivial string link: the zigzag of
each component is pulled straight, and `m` vertical strands remain. -/
theorem framedShortCircuitClosure_one (m k : ℕ) :
    FT.framedShortCircuitClosure m k 1 = 𝟙 (FT.of (List.replicate m true)) :=
  FT.framedShortCircuitClosure_one m k

/-! ### Stabilization -/

/-- The short-circuit closure is compatible with the stabilization: adding `2m` straight strands
after the last strand of a pure braid on `(2k + 1)m` strands does not change its closure. The two
new columns make one more bend in each component, which is pulled straight. -/
theorem framedShortCircuitClosure_stabilization (m k : ℕ)
    (β : ↥(Braid.PureBraidGroup ((2 * k + 1) * m))) :
    FT.framedShortCircuitClosure m (k + 1) (Braid.PureBraidGroup.stabilization m k β) =
      FT.framedShortCircuitClosure m k β :=
  FT.framedShortCircuitClosure_stabilization m k β

/-! ### No arcs -/

/-- For `k = 0` there is one column and nothing is joined: the short-circuit closure of a pure
braid on `m` strands is the braid itself, drawn on `m` strands directed downwards. -/
theorem framedShortCircuitClosure_zero (m : ℕ) (β : ↥(Braid.PureBraidGroup ((2 * 0 + 1) * m))) :
    FT.framedShortCircuitClosure m 0 β =
      FT.colouredBraid (List.replicate m true) (FT.length_shortCircuitWord m 0) β :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- For `k = 0` the short-circuit closure turns products of pure braids into composites of
string links, the left factor on top. -/
theorem framedShortCircuitClosure_zero_mul (m : ℕ)
    (β γ : ↥(Braid.PureBraidGroup ((2 * 0 + 1) * m))) :
    FT.framedShortCircuitClosure m 0 (β * γ) =
      FT.framedShortCircuitClosure m 0 γ ≫ FT.framedShortCircuitClosure m 0 β :=
  (framedShortCircuitClosure_zero m (β * γ)).trans ((FT.colouredBraid_mul _ _ β γ).trans
    (congrArg₂ (· ≫ ·) (framedShortCircuitClosure_zero m γ).symm
      (framedShortCircuitClosure_zero m β).symm))

/-- In the category of framed tangles the tensor power of the one-letter word `[true]`
is the word of as many letters `true`. -/
theorem tensorPow_true : ∀ n : ℕ,
    BraidRep.tensorPow (C := FT) (FT.of [true]) n = FT.of (List.replicate n true)
  | 0 => rfl
  | n + 1 => congrArg (List.cons true) (tensorPow_true n)

/-- For `k = 0` the short-circuit closure is the braid group representation of the braided
category of framed tangles on the tensor powers of a strand directed downwards: the closure of a
pure braid on `m` strands is the image of the braid under `BraidRep.rep`, the tensor power of
the one-letter word `[true]` being the word of `m` letters `true`. -/
theorem framedShortCircuitClosure_zero_eq_rep (m : ℕ) :
    ∃ e : BraidRep.tensorPow (FT.of [true]) ((2 * 0 + 1) * m) = FT.of (List.replicate m true),
      ∀ β : ↥(Braid.PureBraidGroup ((2 * 0 + 1) * m)),
        FT.framedShortCircuitClosure m 0 β =
          eqToHom e.symm ≫ (BraidRep.rep (FT.of [true]) ((2 * 0 + 1) * m) β.1).hom ≫
            eqToHom e := by
  have key : ∀ (n : ℕ) (v : FT) (e : BraidRep.tensorPow (FT.of [true]) n = v)
      (h : List.length (v : List Bool) = n) (β : ↥(Braid.PureBraidGroup n)),
      FT.colouredBraid v h β =
        eqToHom e.symm ≫ (BraidRep.rep (FT.of [true]) n β.1).hom ≫ eqToHom e := by
    intro n v e h β
    subst e
    rw [FT.colouredBraid_tensorPow]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have e : BraidRep.tensorPow (FT.of [true]) ((2 * 0 + 1) * m) =
      FT.of (List.replicate m true) :=
    (tensorPow_true _).trans (congrArg (fun n => FT.of (List.replicate n true)) (by omega))
  exact ⟨e, fun β => (framedShortCircuitClosure_zero m β).trans (key _ _ e _ β)⟩

/-! ### One component, one bend: kinks -/

/-- One component and one bend. The full twist `σ₀²` of the first two strands of a braid on three
strands, which the lower arc joins, closes to a strand with two kinks: the short-circuit closure
is the inverse of the twist of the category of framed tangles, taken twice, that is the straight
ribbon with two full left-handed turns. -/
theorem framedShortCircuitClosure_σ_zero_sq (β : ↥(Braid.PureBraidGroup ((2 * 1 + 1) * 1)))
    (hβ : β.1 = σ ⟨0, by norm_num⟩ ^ 2) :
    FT.framedShortCircuitClosure 1 1 β =
      FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true]) := by
  obtain ⟨b, hb⟩ := β
  subst hβ
  exact FT.zigzag_colouredBraid_σ_zero_sq _ _ rfl hb

/-- Followed by two full right-handed turns of the ribbon, the short-circuit closure of the
full twist `σ₀²` of the first two of three strands is the straight strand: each of the two
crossings of the braid, closed by the lower arc, is a left-handed kink of the blackboard
framing. -/
theorem framedShortCircuitClosure_σ_zero_sq_comp_fullTwist
    (β : ↥(Braid.PureBraidGroup ((2 * 1 + 1) * 1))) (hβ : β.1 = σ ⟨0, by norm_num⟩ ^ 2) :
    FT.framedShortCircuitClosure 1 1 β ≫ FT.fullTwist ≫ FT.fullTwist = 𝟙 (FT.of [true]) := by
  rw [framedShortCircuitClosure_σ_zero_sq β hβ]
  exact FT.twist_inv_app_sq_comp_fullTwist_sq

/-- The short-circuit closure is not constant, and the framing is part of the closed braid: that
of the full twist `σ₀²` of the first two of three strands is not the closure of the trivial
braid. -/
theorem framedShortCircuitClosure_σ_zero_sq_ne_one (β : ↥(Braid.PureBraidGroup ((2 * 1 + 1) * 1)))
    (hβ : β.1 = σ ⟨0, by norm_num⟩ ^ 2) :
    FT.framedShortCircuitClosure 1 1 β ≠ FT.framedShortCircuitClosure 1 1 1 := by
  intro h
  have h' := framedShortCircuitClosure_σ_zero_sq_comp_fullTwist β hβ
  rw [h, framedShortCircuitClosure_one] at h'
  exact FT.fullTwist_comp_fullTwist_ne_id ((Category.id_comp _).symm.trans h')

/-- The kinks are left-handed: the short-circuit closure of the full twist `σ₀²` of the first two
of three strands is not the straight ribbon with two full right-handed turns. -/
theorem framedShortCircuitClosure_σ_zero_sq_ne_fullTwist_sq
    (β : ↥(Braid.PureBraidGroup ((2 * 1 + 1) * 1))) (hβ : β.1 = σ ⟨0, by norm_num⟩ ^ 2) :
    FT.framedShortCircuitClosure 1 1 β ≠ FT.fullTwist ≫ FT.fullTwist := by
  intro h
  have h' := framedShortCircuitClosure_σ_zero_sq_comp_fullTwist β hβ
  rw [h] at h'
  exact FT.fullTwist_pow_four_ne_id h'

/-- The other kink. The full twist `σ₁²` of the last two strands of a braid on three strands,
which the upper arc joins, closes to the same strand with two kinks: the inverse of the twist,
taken twice. -/
theorem framedShortCircuitClosure_σ_one_sq (β : ↥(Braid.PureBraidGroup ((2 * 1 + 1) * 1)))
    (hβ : β.1 = σ ⟨1, by norm_num⟩ ^ 2) :
    FT.framedShortCircuitClosure 1 1 β =
      FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true]) := by
  obtain ⟨b, hb⟩ := β
  subst hβ
  exact FT.zigzag_colouredBraid_σ_one_sq _ _ rfl hb

/-- Which strands the arcs join. The full twist `σ₀²` of the first two of three strands, drawn
next to the lower arc, with the full twist `σ₁²` of the last two strands on top of it, next to
the upper arc: each twist is next to the arc that joins its two strands and becomes two kinks, so
that the short-circuit closure of `σ₁² σ₀²` is the inverse of the twist taken four times, the
straight ribbon with four full left-handed turns. -/
theorem framedShortCircuitClosure_σ_one_sq_mul_σ_zero_sq
    (β : ↥(Braid.PureBraidGroup ((2 * 1 + 1) * 1)))
    (hβ : β.1 = σ ⟨1, by norm_num⟩ ^ 2 * σ ⟨0, by norm_num⟩ ^ 2) :
    FT.framedShortCircuitClosure 1 1 β =
      (FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true])) ≫
        FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true]) := by
  obtain ⟨b, hb⟩ := β
  subst hβ
  exact (FT.framedShortCircuitClosure_eq 1 1 _).trans
    (FT.zigzag_colouredBraid_σ_one_sq_mul_σ_zero_sq _ _ _ rfl rfl hb)

/-- The short-circuit closure is not injective: the full twists `σ₀²` and `σ₁²` of the first two
and of the last two of three strands are different pure braids with the same closure. -/
theorem exists_ne_framedShortCircuitClosure_eq :
    ∃ β γ : ↥(Braid.PureBraidGroup ((2 * 1 + 1) * 1)),
      β.1 = σ ⟨0, by norm_num⟩ ^ 2 ∧ γ.1 = σ ⟨1, by norm_num⟩ ^ 2 ∧ β ≠ γ ∧
        FT.framedShortCircuitClosure 1 1 β = FT.framedShortCircuitClosure 1 1 γ := by
  refine ⟨⟨_, Braid.PureBraidGroup.σ_sq_mem _⟩, ⟨_, Braid.PureBraidGroup.σ_sq_mem _⟩, rfl, rfl,
    fun h => ?_, ?_⟩
  · refine commutator_σ_sq_ne_one ?_
    have h' : σ (0 : Fin (3 - 1)) ^ 2 = σ (1 : Fin (3 - 1)) ^ 2 := congrArg Subtype.val h
    rw [h']
    exact commutatorElement_self _
  · rw [framedShortCircuitClosure_σ_zero_sq _ rfl, framedShortCircuitClosure_σ_one_sq _ rfl]

/-! ### Two components, no bend -/

/-- Two components and no bend. The short-circuit closure of the full twist `σ₀²` of two strands
is the string link in which the two components are linked once: the braiding of two strands
directed downwards, taken twice. -/
theorem framedShortCircuitClosure_zero_σ_sq (β : ↥(Braid.PureBraidGroup ((2 * 0 + 1) * 2)))
    (hβ : β.1 = σ ⟨0, by norm_num⟩ ^ 2) :
    FT.framedShortCircuitClosure 2 0 β =
      (β_ (FT.of [true]) (FT.of [true])).hom ≫ (β_ (FT.of [true]) (FT.of [true])).hom := by
  obtain ⟨b, hb⟩ := β
  subst hβ
  refine (framedShortCircuitClosure_zero 2 _).trans ?_
  refine (FT.colouredBraid_σ_zero_sq true true [] _ _ rfl hb).trans ?_
  exact (whiskerRight_id _).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The string link with two components linked once is not the trivial string link. -/
theorem framedShortCircuitClosure_zero_σ_sq_ne_id (β : ↥(Braid.PureBraidGroup ((2 * 0 + 1) * 2)))
    (hβ : β.1 = σ ⟨0, by norm_num⟩ ^ 2) :
    FT.framedShortCircuitClosure 2 0 β ≠ 𝟙 (FT.of [true, true]) := by
  rw [framedShortCircuitClosure_zero_σ_sq β hβ, FramedRibbonSanity.braiding_hom_singleton]
  exact FramedHom.comp_crossing_crossing_ne_strands true

/-! ### The string link -/

/-- The short-circuit closure of the trivial braid is the trivial string link. -/
theorem shortCircuitClosure_one (m k : ℕ) :
    (FT.shortCircuitClosure m k 1).1 = FT.unframe (𝟙 (FT.of (List.replicate m true))) :=
  congrArg FT.unframe (framedShortCircuitClosure_one m k)

/-- The string link does not change under the stabilization: `S_{k+1}` of a pure braid with `2m`
straight strands added after its last strand is `S_k` of the braid. -/
theorem shortCircuitClosure_stabilization (m k : ℕ)
    (β : ↥(Braid.PureBraidGroup ((2 * k + 1) * m))) :
    FT.shortCircuitClosure m (k + 1) (Braid.PureBraidGroup.stabilization m k β) =
      FT.shortCircuitClosure m k β :=
  Subtype.ext (congrArg FT.unframe (framedShortCircuitClosure_stabilization m k β))

/-- For `k = 0` the string link is the pure braid itself, on strands directed downwards. -/
theorem shortCircuitClosure_zero (m : ℕ) (β : ↥(Braid.PureBraidGroup ((2 * 0 + 1) * m))) :
    (FT.shortCircuitClosure m 0 β).1 =
      FT.unframe (FT.colouredBraid (List.replicate m true) (FT.length_shortCircuitWord m 0) β) :=
  congrArg FT.unframe (framedShortCircuitClosure_zero m β)

/-- Two full left-handed turns of the framing of one strand are no part of the string link. -/
theorem unframe_twist_inv_app_sq :
    FT.unframe (m := 1) (FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true])) =
      FT.unframe (m := 1) (𝟙 (FT.of [true])) := by
  refine FT.unframe_eq_unframe_iff.2 ⟨fun _ => 2, ?_⟩
  rw [FT.strandTwists_one, FT.strandTwistAut_zpow_two_hom, FT.twist_hom_app_generator]
  exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans
    FT.twist_inv_app_sq_comp_fullTwist_sq)

/-- A long knot does not see kinks: with one component and one bend, the full twist `σ₀²` of the
first two of three strands, which the lower arc joins, closes to the trivial long knot. -/
theorem shortCircuitClosure_σ_zero_sq (β : ↥(Braid.PureBraidGroup ((2 * 1 + 1) * 1)))
    (hβ : β.1 = σ ⟨0, by norm_num⟩ ^ 2) :
    (FT.shortCircuitClosure 1 1 β).1 = FT.unframe (m := 1) (𝟙 (FT.of [true])) :=
  (congrArg FT.unframe (framedShortCircuitClosure_σ_zero_sq β hβ)).trans unframe_twist_inv_app_sq

/-- Nor is the full twist `σ₁²` of the last two of three strands, which the upper arc joins,
anything but the trivial long knot. -/
theorem shortCircuitClosure_σ_one_sq (β : ↥(Braid.PureBraidGroup ((2 * 1 + 1) * 1)))
    (hβ : β.1 = σ ⟨1, by norm_num⟩ ^ 2) :
    (FT.shortCircuitClosure 1 1 β).1 = FT.unframe (m := 1) (𝟙 (FT.of [true])) :=
  (congrArg FT.unframe (framedShortCircuitClosure_σ_one_sq β hβ)).trans unframe_twist_inv_app_sq

/-- Two components and no bend: the full twist `σ₀²` closes to the string link in which the two
components are linked once. -/
theorem shortCircuitClosure_zero_σ_sq (β : ↥(Braid.PureBraidGroup ((2 * 0 + 1) * 2)))
    (hβ : β.1 = σ ⟨0, by norm_num⟩ ^ 2) :
    (FT.shortCircuitClosure 2 0 β).1 = FT.unframe (m := 2)
      ((β_ (FT.of [true]) (FT.of [true])).hom ≫ (β_ (FT.of [true]) (FT.of [true])).hom) :=
  congrArg FT.unframe (framedShortCircuitClosure_zero_σ_sq β hβ)

/-- The short-circuit closure is not constant: two components linked once are not the trivial
string link, however their framings are turned. -/
theorem shortCircuitClosure_zero_σ_sq_ne_one (β : ↥(Braid.PureBraidGroup ((2 * 0 + 1) * 2)))
    (hβ : β.1 = σ ⟨0, by norm_num⟩ ^ 2) :
    FT.shortCircuitClosure 2 0 β ≠ FT.shortCircuitClosure 2 0 1 := by
  intro h
  replace h := congrArg Subtype.val h
  rw [shortCircuitClosure_zero_σ_sq β hβ, shortCircuitClosure_one] at h
  obtain ⟨a, ha⟩ := FT.unframe_eq_unframe_iff.1 h
  have h' := congrArg FT.linkingScalar ha
  rw [FT.linkingScalar_comp_strandTwists, FT.linkingScalar_braiding_sq] at h'
  exact absurd (h'.trans FT.linkingScalar_id) (by norm_num)

/-- The short-circuit closure is not injective: two different pure braids on three strands close
to the trivial long knot. -/
theorem exists_ne_shortCircuitClosure_eq :
    ∃ β γ : ↥(Braid.PureBraidGroup ((2 * 1 + 1) * 1)), β ≠ γ ∧
      FT.shortCircuitClosure 1 1 β = FT.shortCircuitClosure 1 1 γ := by
  obtain ⟨β, γ, -, -, hne, h⟩ := exists_ne_framedShortCircuitClosure_eq
  exact ⟨β, γ, hne, Subtype.ext (congrArg FT.unframe h)⟩

/-! ### The string links among the tangles up to framing -/

/-- Straight strands are a string link. -/
theorem unframe_id_mem_stringLinks (m : ℕ) :
    FT.unframe (𝟙 (FT.of (List.replicate m true))) ∈ FT.stringLinks m :=
  shortCircuitClosure_one m 0 ▸ (FT.shortCircuitClosure m 0 1).2

/-- A closed component is not allowed: the round ring is no string link without components. -/
theorem exists_notMem_stringLinks_zero :
    ∃ r : FT.of (List.replicate 0 true) ⟶ FT.of (List.replicate 0 true),
      FT.IsMember r FramedTangleB.ring ∧ FT.unframe r ∉ FT.stringLinks 0 := by
  have hr : FramedTangleB.ring.HasEnds [] [] :=
    ⟨FramedTangleB.ring_botWord, FramedTangleB.ring_topWord⟩
  obtain ⟨r, hr'⟩ : ∃ r : FramedHom [] [], r.IsClassOf FramedTangleB.ring :=
    ⟨_, FramedHom.isClassOf_mk _ hr⟩
  refine ⟨r, hr', ?_⟩
  rintro ⟨L, ⟨a, T, hT, -⟩, hL⟩
  obtain ⟨b, hb⟩ := FT.unframe_eq_unframe_iff.1 hL
  obtain rfl : L = r := (Category.comp_id L).symm.trans hb
  exact absurd (hT.components hr').2 (by norm_num)

/-- Strands may not change places: the crossing of two strands is no string link. -/
theorem unframe_crossing_notMem_stringLinks :
    FT.unframe (m := 2) (β_ (FT.of [true]) (FT.of [true])).hom ∉ FT.stringLinks 2 := by
  rintro ⟨L, ⟨a, T, hT, hord⟩, hL⟩
  obtain ⟨b, hb⟩ := FT.unframe_eq_unframe_iff.1 hL
  have hX : FramedHom.Admits (v := [true, true]) (w := [true, true])
      (β_ (FT.of [true]) (FT.of [true])).hom [(0 : ℕ), 1] [1, 0] := by
    rw [FramedRibbonSanity.braiding_hom_singleton]
    exact (FramedHom.isClassOf_mk _ _).admits_iff.2
      ((admits_crossing_iff true (!true) (!true)).2 ⟨0, 1, rfl, rfl⟩)
  rw [← hb] at hX
  obtain ⟨mid, h1, h2⟩ := (FramedHom.stacking.admits_comp_iff (u := List.replicate 2 true)
    (v := List.replicate 2 true) (w := List.replicate 2 true) L (FT.strandTwists 2 b)).1 hX
  obtain rfl := T.toTangleB.eq_of_admits_of_fst_arc_lt_iff
    (fun s hs => by rw [hT.1.1] at hs; exact List.eq_of_mem_replicate hs)
    (fun s hs => by rw [hT.1.2] at hs; exact List.eq_of_mem_replicate hs)
    hord (hT.admits_iff.1 h1)
  exact absurd (FT.eq_of_admits_strandTwists 2 b h2) (by decide)

end TangleB.ShortCircuitSanity
