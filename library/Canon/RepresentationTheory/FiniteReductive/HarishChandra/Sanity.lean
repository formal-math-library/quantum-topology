import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SignSeries
import Canon.RepresentationTheory.FiniteReductive.HarishChandra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.GroupTheory.SpecificGroups.Alternating

noncomputable section

namespace HarishChandraSanity

universe u

open CategoryTheory MonoidalCategory Polynomial SemidirectProduct Module FiniteGroupOfLieType

theorem isIrreducible_trivial (K : Type) [Field K] (G : Type) [Group G] :
    Representation.IsIrreducible (Representation.trivial K G K) where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top S := (eq_bot_or_eq_top S.toSubmodule).imp
    (fun h ↦ Subrepresentation.toSubmodule_injective h)
    (fun h ↦ Subrepresentation.toSubmodule_injective h)

theorem trivial_character (K : Type) [Field K] (G : Type) [Group G] :
    (FDRep.of (Representation.trivial K G K)).character = fun _ ↦ 1 := by
  funext g
  show LinearMap.trace K K (Representation.trivial K G K g) = 1
  simp

theorem inner_one_one {K : Type} [Field K] [CharZero K] {G : Type} [Group G] (_ : Fintype G) :
    MonoidAlgebra.classFunctionInner (fun _ : G ↦ (1 : K)) (fun _ ↦ 1) ≠ 0 := by
  simp [MonoidAlgebra.classFunctionInner]

theorem harishChandraInduction_bot_top {K : Type} [Field K] [CharZero K] {G : Type} [CommGroup G]
    [Fintype G] (β : (⊤ : Subgroup G) → K) (g : G) :
    harishChandraInduction K ⊥ ⊤ β g = β ⟨g, Subgroup.mem_top g⟩ := by
  classical
  have hμ : ∀ h : (⊤ : Subgroup G), harishChandraCharacter K ⊥ ⊤ (g, h⁻¹) =
      if (h : G) = g then (Nat.card G : K) else 0 := by
    intro h
    have hx : ∀ x : G,
        x⁻¹ * g * x * ((h⁻¹ : (⊤ : Subgroup G)) : G) ∈ (⊥ : Subgroup G) ↔
          (h : G) = g := fun x ↦ by
      rw [Subgroup.mem_bot, Subgroup.coe_inv, mul_comm x⁻¹ g, inv_mul_cancel_right,
        mul_inv_eq_one, eq_comm]
    unfold harishChandraCharacter
    dsimp only
    split_ifs with hg
    · rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ (hx x).2 hg), Subgroup.card_bot]
      simp
    · have : IsEmpty {x : G // x⁻¹ * g * x * ((h⁻¹ : (⊤ : Subgroup G)) : G) ∈
          (⊥ : Subgroup G)} := ⟨fun x ↦ hg ((hx x.1).1 x.2)⟩
      simp only [Nat.card_of_isEmpty, Nat.cast_zero, mul_zero]
  unfold harishChandraInduction bimoduleInduction
  simp only [LinearMap.coe_mk, AddHom.coe_mk, hμ, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup G))]
  · rw [if_pos rfl, ← mul_assoc, ← Nat.card_eq_fintype_card, Subgroup.card_top,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.card_pos (α := G)).ne'), one_mul]
  · intro h _ hne
    rw [if_neg fun hg ↦ hne (Subtype.ext hg)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- An irreducible complex character `χ` with `⟨χ, 1⟩ ≠ 0` is the trivial character
(orthogonality of characters). -/
theorem eq_one_of_inner_one_ne_zero {G : Type} [Group G] [Fintype G] (V : FDRep ℂ G)
    (hV : Representation.IsIrreducible V.ρ)
    (h : MonoidAlgebra.classFunctionInner V.character (fun _ ↦ (1 : ℂ)) ≠ 0) :
    V.character = fun _ ↦ 1 := by
  have := hV
  have := isIrreducible_trivial ℂ G
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 (Nat.card_pos (α := G)).ne')
  have ho := Representation.char_orthonormal V.ρ (Representation.trivial ℂ G ℂ)
  have htriv : ∀ g, (Representation.trivial ℂ G ℂ).character g = 1 := fun g ↦
    congrFun (trivial_character ℂ G) g
  simp only [htriv, mul_one] at ho
  have hne : (Nat.card G : ℂ)⁻¹ * ∑ g : G, V.character g ≠ 0 := by
    simpa [MonoidAlgebra.classFunctionInner, Nat.card_eq_fintype_card] using h
  split_ifs at ho with he
  · obtain ⟨φ⟩ := he
    exact ((Representation.char_iso φ).symm.trans (funext htriv) :)
  · exact absurd ho hne

/-- The zero class function has no Harish-Chandra series. -/
theorem harishChandraSeries_zero {G : Type} [Group G] [Fintype G] (U L : Subgroup G) :
    harishChandraSeries ℂ U L 0 = ∅ := by
  ext χ
  simp [harishChandraSeries, irreducibleConstituents, MonoidAlgebra.classFunctionInner]

/-- For `L = G` (`U = 1`), the trivial character lies in the series above `(G, 1)`. -/
theorem one_mem_harishChandraSeries_top {G : Type} [CommGroup G] [Fintype G] :
    (fun _ ↦ (1 : ℂ)) ∈ harishChandraSeries ℂ (⊥ : Subgroup G) ⊤ (fun _ ↦ 1) := by
  have hR : harishChandraInduction ℂ (⊥ : Subgroup G) ⊤ (fun _ ↦ (1 : ℂ)) = fun _ ↦ 1 :=
    funext fun g ↦ harishChandraInduction_bot_top _ g
  simp only [harishChandraSeries, irreducibleConstituents, Set.mem_ofPred_eq, hR]
  exact ⟨⟨FDRep.of (Representation.trivial ℂ G ℂ), isIrreducible_trivial ℂ G,
    trivial_character ℂ G⟩, inner_one_one _⟩

/-- For `G` commutative, `L = G`, `U = 1`: `E(G,(G,1)) = {1}`. -/
theorem harishChandraSeries_top_one {G : Type} [CommGroup G] [Fintype G] :
    harishChandraSeries ℂ (⊥ : Subgroup G) ⊤ (fun _ ↦ 1) = {fun _ ↦ (1 : ℂ)} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨one_mem_harishChandraSeries_top, ?_⟩
  have hR : harishChandraInduction ℂ (⊥ : Subgroup G) ⊤ (fun _ ↦ (1 : ℂ)) = fun _ ↦ 1 :=
    funext fun g ↦ harishChandraInduction_bot_top _ g
  rintro χ ⟨⟨V, hV, rfl⟩, h⟩
  rw [hR] at h
  exact eq_one_of_inner_one_ne_zero V hV (by convert h)

/-- The trivial character is in the principal series (`T = G` commutative, `U = 1`). -/
theorem one_mem_principalSeries {G : Type} [CommGroup G] [Fintype G] :
    (fun _ ↦ (1 : ℂ)) ∈ principalSeries ℂ (⊥ : Subgroup G) ⊤ :=
  Set.mem_biUnion (x := fun _ ↦ (1 : ℂ))
    ⟨FDRep.of (Representation.trivial ℂ (⊤ : Subgroup G) ℂ),
      isIrreducible_trivial ℂ (⊤ : Subgroup G), trivial_character ℂ (⊤ : Subgroup G)⟩
    one_mem_harishChandraSeries_top

/-- Each series above an irreducible `θ` of `T` is contained in the principal series. -/
theorem harishChandraSeries_subset_principalSeries {G : Type} [Group G] [Fintype G]
    (U T : Subgroup G) (θ : T → ℂ) (V : FDRep ℂ T) (hV : Representation.IsIrreducible V.ρ)
    (hθ : V.character = θ) : harishChandraSeries ℂ U T θ ⊆ principalSeries ℂ U T :=
  Set.subset_biUnion_of_mem (u := fun θ ↦ harishChandraSeries ℂ U T θ) ⟨V, hV, hθ⟩

/-- `U = G`, `L = 1`: `R_1^G(θ)` is the constant `θ(1)`, since `μ(g, 1) = |U|⁻¹ · #G = 1`. -/
theorem harishChandraInduction_top_bot {G : Type} [Group G] [Fintype G]
    (θ : (⊥ : Subgroup G) → ℂ) (g : G) :
    harishChandraInduction ℂ ⊤ ⊥ θ g = θ 1 := by
  unfold harishChandraInduction bimoduleInduction harishChandraCharacter
  simp [Nat.card_eq_fintype_card]
  rfl

/-- The sign character of `ℤ/2` into `ℂ`. -/
def signC : Multiplicative (ZMod 2) → ℂ := fun g ↦ if g = 1 then 1 else -1

/-- Exclusion: for `G = ℤ/2`, `U = G`, `T = 1`, `R_1^G(θ) = θ(1) · 1`, so the sign character is
not in the principal series (it is orthogonal to `1`). -/
theorem signC_notMem_principalSeries :
    signC ∉ principalSeries ℂ (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊥ := by
  intro h
  simp only [principalSeries, Set.mem_iUnion] at h
  obtain ⟨θ, -, -, hne⟩ := h
  have hR : harishChandraInduction ℂ (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊥ θ =
      fun _ ↦ θ 1 := funext (harishChandraInduction_top_bot θ)
  rw [hR] at hne
  apply hne
  simp only [MonoidAlgebra.classFunctionInner]
  have hx : ∀ x : Multiplicative (ZMod 2), x = Multiplicative.ofAdd 0 ∨
      x = Multiplicative.ofAdd 1 := by decide
  have hs : ∀ _ : Fintype (Multiplicative (ZMod 2)), ∑ g, signC g = 0 := fun _ ↦ by
    rw [Fintype.sum_eq_add (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) (by decide)
      fun x h ↦ ((hx x).elim h.1 h.2).elim]
    simp only [signC, ofAdd_zero, if_pos]
    rw [if_neg (by decide)]
    ring
  rw [← Finset.sum_mul, hs, zero_mul, mul_zero]

/-- Rank zero (`S = ∅`): every irreducible character, e.g. the trivial one, is cuspidal. -/
theorem one_mem_cuspidalCharacters_empty {G : Type} [Group G] [Fintype G]
    (UI LI : Finset Empty → Subgroup G) :
    (fun _ ↦ (1 : ℂ)) ∈ cuspidalCharacters ℂ UI LI :=
  ⟨⟨FDRep.of (Representation.trivial ℂ G ℂ), isIrreducible_trivial ℂ G,
      trivial_character ℂ G⟩,
    fun _ hI ↦ absurd (Finset.ext fun x ↦ x.elim) hI⟩

/-- The zero function is not a cuspidal character (it is not irreducible). -/
theorem zero_not_mem_cuspidalCharacters {G : Type} [Group G] [Fintype G] {S : Type}
    [Fintype S] (UI LI : Finset S → Subgroup G) :
    (0 : G → ℂ) ∉ cuspidalCharacters ℂ UI LI := by
  rintro ⟨⟨V, hV, hχ⟩, -⟩
  have h1 := congrFun hχ 1
  rw [FDRep.char_one, Pi.zero_apply, Nat.cast_eq_zero] at h1
  have := hV
  have : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact (bot_ne_top : (⊥ : Subrepresentation V.ρ) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective (Submodule.ext fun v ↦ by
        rw [Subsingleton.elim v 0]
        exact ⟨fun _ ↦ Submodule.zero_mem _, fun _ ↦ Submodule.zero_mem _⟩))
  exact Module.finrank_pos.ne' h1

/-- Cuspidality bites: for `S = {∗}`, `I = ∅ ⊊ S` with `L_∅ = G`, `U_∅ = 1`, the trivial
character is irreducible but not cuspidal, since `*R_G^G(1) = 1 ≠ 0`. -/
theorem one_not_mem_cuspidalCharacters {G : Type} [Group G] [Fintype G] :
    (fun _ ↦ (1 : ℂ)) ∉ cuspidalCharacters ℂ (fun _ : Finset Unit ↦ (⊥ : Subgroup G))
      (fun _ ↦ ⊤) := by
  rintro ⟨-, h⟩
  have h1 := congrFun (h ∅ (by decide)) 1
  unfold harishChandraRestriction bimoduleInduction harishChandraCharacter at h1
  simp at h1
  rw [← Nat.cast_sum, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at h1
  exact Nat.card_ne_zero.2 ⟨⟨⟨1, by simp⟩⟩, inferInstance⟩ (h1 1 (Finset.mem_univ _))

/-- Nothing lies above the empty set of characters. -/
theorem charactersAbove_empty {N L : Type} [Group N] [Finite N] [Group L] [Finite L]
    (ι : L →* N) : charactersAbove ℂ ι ∅ = ∅ := by
  ext χ; simp [charactersAbove]

/-- For `ι = id`, the trivial character lies above itself. -/
theorem one_mem_charactersAbove_id {G : Type} [Group G] [Fintype G] :
    (fun _ ↦ (1 : ℂ)) ∈ charactersAbove ℂ (MonoidHom.id G) {fun _ ↦ 1} := by
  refine ⟨⟨FDRep.of (Representation.trivial ℂ G ℂ), isIrreducible_trivial ℂ G,
    trivial_character ℂ G⟩, fun _ ↦ 1, Set.mem_singleton _, ?_⟩
  simp only [irreducibleConstituents, Set.mem_ofPred_eq]
  exact ⟨⟨FDRep.of (Representation.trivial ℂ G ℂ), isIrreducible_trivial ℂ G,
    trivial_character ℂ G⟩, inner_one_one _⟩

theorem mem_conjCharStabilizer {K N : Type} [Group N] {L : Subgroup N} [L.Normal] {ψ : L → K}
    {n : N} :
    n ∈ L.conjCharStabilizer K ψ ↔ ∀ l, ψ (MulAut.conjNormal n l) = ψ l := Iff.rfl

/-- In a commutative group every function on `L` is invariant: `N_ψ = N`. -/
theorem conjCharStabilizer_eq_top_of_comm {N : Type} [CommGroup N] (L : Subgroup N) [L.Normal]
    (ψ : L → ℚ) : L.conjCharStabilizer ℚ ψ = ⊤ :=
  eq_top_iff.2 fun n _ ↦ mem_conjCharStabilizer.2 fun l ↦ congrArg ψ (Subtype.ext (by
    rw [MulAut.conjNormal_apply, mul_right_comm, mul_inv_cancel, one_mul]))

/-- In `S₃`, `(0 1)` does not fix `l ↦ l(0)` on `L = S₃`: it conjugates `(0 2)` to `(1 2)`. -/
theorem swap_not_mem_conjCharStabilizer :
    Equiv.swap (0 : Fin 3) 1 ∉ (⊤ : Subgroup (Equiv.Perm (Fin 3))).conjCharStabilizer (Fin 3)
      (fun l ↦ (l : Equiv.Perm (Fin 3)) 0) := by
  intro h
  have h1 : (MulAut.conjNormal (Equiv.swap (0 : Fin 3) 1)
      (⟨Equiv.swap 0 2, Subgroup.mem_top _⟩ : (⊤ : Subgroup (Equiv.Perm (Fin 3)))) :
        Equiv.Perm (Fin 3)) 0 = Equiv.swap (0 : Fin 3) 2 0 :=
    h ⟨Equiv.swap 0 2, Subgroup.mem_top _⟩
  rw [MulAut.conjNormal_apply] at h1
  exact absurd h1 (by decide)

/-- `W(ψ)` is trivial for `L = N`. -/
theorem card_stabilizerQuotient_top {N : Type} [Group N] (ψ : (⊤ : Subgroup N) → ℚ) :
    Nat.card ((⊤ : Subgroup N).stabilizerQuotient ℚ ψ) = 1 :=
  Subgroup.index_eq_one.2 (Subgroup.subgroupOf_eq_top.2 le_top)

/-- `W(ψ) ≅ N` for `L = 1`. -/
theorem card_stabilizerQuotient_bot {N : Type} [Group N] (ψ : (⊥ : Subgroup N) → ℚ) :
    Nat.card ((⊥ : Subgroup N).stabilizerQuotient ℚ ψ) = Nat.card N := by
  have h : (⊥ : Subgroup N).conjCharStabilizer ℚ ψ = ⊤ :=
    eq_top_iff.2 fun _ _ ↦ mem_conjCharStabilizer.2 fun _ ↦ congrArg ψ (Subsingleton.elim _ _)
  show Subgroup.index _ = _
  rw [Subgroup.bot_subgroupOf, Subgroup.index_bot, h, Subgroup.card_top]

/-- For `L = 1`, `N(L) = N` and `W_G(L) ≅ N`. -/
theorem card_leviRelativeWeylGroup_bot {G : Type} [Group G] (N : Subgroup G) :
    Nat.card ((⊥ : Subgroup G).leviRelativeWeylGroup N) = Nat.card N := by
  have h : (⊥ : Subgroup G).relativeNormalizer N = N := by
    rw [Subgroup.relativeNormalizer, Subgroup.normalizer_eq_top_iff.2 inferInstance, top_inf_eq,
      sup_bot_eq]
  show Subgroup.index _ = _
  rw [Subgroup.bot_subgroupOf, Subgroup.index_bot, h]

/-- `W_G(G) = 1`. -/
theorem card_leviRelativeWeylGroup_top {G : Type} [Group G] (N : Subgroup G) :
    Nat.card ((⊤ : Subgroup G).leviRelativeWeylGroup N) = 1 :=
  Subgroup.index_eq_one.2 (Subgroup.subgroupOf_eq_top.2 le_top)

/-- `W(λ) = 1` for `L = G`. -/
theorem card_relativeWeylStabilizer_top {G : Type} [Group G] (N : Subgroup G)
    (ψ : (⊤ : Subgroup G) → ℚ) :
    Nat.card ((⊤ : Subgroup G).relativeWeylStabilizer N ℚ ψ) = 1 :=
  Subgroup.index_eq_one.2 (Subgroup.subgroupOf_eq_top.2 fun _ _ ↦
    Subgroup.mem_subgroupOf.2 (Subgroup.mem_top _))

/-- `W(λ) ≅ N` for `L = 1`: `N(1) = N` and every `λ` on the trivial group is stable. -/
theorem card_relativeWeylStabilizer_bot {G : Type} [Group G] (N : Subgroup G)
    (ψ : (⊥ : Subgroup G) → ℚ) :
    Nat.card ((⊥ : Subgroup G).relativeWeylStabilizer N ℚ ψ) = Nat.card N := by
  have h : (⊥ : Subgroup G).relativeNormalizer N = N := by
    rw [Subgroup.relativeNormalizer, Subgroup.normalizer_eq_top_iff.2 inferInstance, top_inf_eq,
      sup_bot_eq]
  have hL : ∀ l : (⊥ : Subgroup G).subgroupOf ((⊥ : Subgroup G).relativeNormalizer N),
      l = 1 := fun l ↦
    Subtype.ext (Subtype.ext (Subgroup.mem_bot.1 (Subgroup.mem_subgroupOf.1 l.2)))
  have hS : Subgroup.conjCharStabilizer ℚ
      ((⊥ : Subgroup G).subgroupOf ((⊥ : Subgroup G).relativeNormalizer N))
      (fun l ↦ ψ ⟨l.1.1, l.2⟩) = ⊤ :=
    eq_top_iff.2 fun n _ ↦ mem_conjCharStabilizer.2 fun l ↦ by
      rw [hL (MulAut.conjNormal n l), hL l]
  have hLb : (⊥ : Subgroup G).subgroupOf ((⊥ : Subgroup G).relativeNormalizer N) = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).2 fun x hx ↦ congrArg Subtype.val (hL ⟨x, hx⟩)
  show Subgroup.index _ = _
  rw [hS]
  change Subgroup.relIndex _ ⊤ = _
  rw [Subgroup.relIndex_top_right, hLb, Subgroup.index_bot, h]

/-- The subgroup generated by a transposition of `Fin 3` is `{1, (a b)}`. -/
theorem mem_zpowers_swap {a b : Fin 3} {x : Equiv.Perm (Fin 3)} :
    x ∈ Subgroup.zpowers (Equiv.swap a b) ↔ x = 1 ∨ x = Equiv.swap a b := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (fun h ↦ h ▸ Subgroup.one_mem _)
    fun h ↦ h ▸ Subgroup.mem_zpowers _⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  refine Int.induction_on n (by simp) ?_ ?_
  · intro k ih
    rcases ih with h | h <;> simp [zpow_add_one, h]
  · intro k ih
    rcases ih with h | h <;> simp [zpow_sub_one, h]

/-- `G = S₃`, `N = ⟨(0 1)⟩`, `L = ⟨(0 2)⟩`: `N_G(L) ∩ N = 1`, so `N(L) = L` and `W_G(L) = 1`
(whereas `N ⊔ L = S₃`). -/
theorem card_leviRelativeWeylGroup_swap :
    Nat.card ((Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2)).leviRelativeWeylGroup
      (Subgroup.zpowers (Equiv.swap 0 1))) = 1 := by
  refine Subgroup.index_eq_one.2 (Subgroup.subgroupOf_eq_top.2 (sup_le ?_ le_rfl))
  rintro n ⟨hnN, hn⟩
  rcases mem_zpowers_swap.1 hn with rfl | rfl
  · exact Subgroup.one_mem _
  · have h := (Subgroup.mem_normalizer_iff.1 hnN (Equiv.swap 0 2)).1 (Subgroup.mem_zpowers _)
    rcases mem_zpowers_swap.1 h with h | h <;> revert h <;> decide

theorem relativeNormalizer_alternating :
    (alternatingGroup (Fin 3)).relativeNormalizer ⊤ = ⊤ := by
  rw [Subgroup.relativeNormalizer, Subgroup.normalizer_eq_top_iff.2 inferInstance, inf_top_eq,
    top_sup_eq]

/-- `G = S₃`, `N = G`, `L = A₃ ⊴ G`: `N(L) = G` and `W_G(L) = G/A₃` has order `2`. -/
theorem card_leviRelativeWeylGroup_alternating :
    Nat.card ((alternatingGroup (Fin 3)).leviRelativeWeylGroup ⊤) = 2 := by
  show Subgroup.index _ = _
  rw [relativeNormalizer_alternating]
  change Subgroup.relIndex _ ⊤ = _
  rw [Subgroup.relIndex_top_right, alternatingGroup.index_eq_two]

/-- A function on `A₃` separating the two `3`-cycles: `l ↦ [l(0) = 1]`. -/
def cycleIndicator (l : alternatingGroup (Fin 3)) : ℚ :=
  if (l : Equiv.Perm (Fin 3)) 0 = 1 then 1 else 0

/-- `G = S₃`, `N = G`, `L = A₃`, `λ = [l(0) = 1]`: the transpositions swap the two `3`-cycles,
so `N(L)_λ = A₃` and `W(λ) = 1`, although `W_G(L)` has order `2`. -/
theorem card_relativeWeylStabilizer_alternating :
    Nat.card ((alternatingGroup (Fin 3)).relativeWeylStabilizer ⊤ ℚ cycleIndicator) = 1 := by
  refine Subgroup.index_eq_one.2 (Subgroup.subgroupOf_eq_top.2 fun n hn ↦ ?_)
  rw [Subgroup.mem_subgroupOf, Equiv.Perm.mem_alternatingGroup]
  have hc : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have h := mem_conjCharStabilizer.1 hn
    ⟨⟨Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2, by
      rw [relativeNormalizer_alternating]; exact Subgroup.mem_top _⟩, Subgroup.mem_subgroupOf.2 hc⟩
  simp only [cycleIndicator, MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv] at h
  have key : ∀ σ : Equiv.Perm (Fin 3),
      (σ * (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * σ⁻¹ : Equiv.Perm (Fin 3)) 0 = 1 →
        Equiv.Perm.sign σ = 1 := by
    decide
  have hB : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 1 := by decide
  by_contra hs
  have hA : ¬((n : Equiv.Perm (Fin 3)) * (Equiv.swap 0 1 * Equiv.swap 1 2) *
      (n : Equiv.Perm (Fin 3))⁻¹ : Equiv.Perm (Fin 3)) 0 = 1 := fun hA ↦ hs (key _ hA)
  simp only [hA, hB, if_true, if_false] at h
  exact zero_ne_one h

/-- `G = S₃`, `N = G`, `L = A₃`, `λ = 1`: every element stabilises `λ`, so `W(1) = W_G(A₃)` has
order `2`. -/
theorem card_relativeWeylStabilizer_alternating_one :
    Nat.card ((alternatingGroup (Fin 3)).relativeWeylStabilizer ⊤ ℚ fun _ ↦ 1) = 2 := by
  have hS : Subgroup.conjCharStabilizer ℚ
      ((alternatingGroup (Fin 3)).subgroupOf ((alternatingGroup (Fin 3)).relativeNormalizer ⊤))
      (fun _ ↦ (1 : ℚ)) = ⊤ :=
    eq_top_iff.2 fun _ _ ↦ mem_conjCharStabilizer.2 fun _ ↦ rfl
  show Subgroup.index _ = _
  rw [hS]
  change Subgroup.relIndex _ ⊤ = _
  rw [Subgroup.relIndex_top_right]
  change (alternatingGroup (Fin 3)).relIndex _ = _
  rw [relativeNormalizer_alternating, Subgroup.relIndex_top_right, alternatingGroup.index_eq_two]

section Roots
variable {B W Φ : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [MulAction W Φ]
  (δ : B → Φ)

/-- `s_j(α_j) ∈ Φ_L` for `Δ_L = {α_j}`: `Φ_L` is the `W_L`-orbit, not `Δ_L`. -/
theorem simple_smul_mem_leviRoots (j : B) : cs.simple j • δ j ∈ cs.leviRoots δ {j} :=
  ⟨cs.simple j, Subgroup.subset_closure ⟨j, rfl, rfl⟩, j, rfl, rfl⟩

/-- Exclusion: for `Δ_L = ∅`, `Φ_L = ∅`, so no simple root lies in it. -/
theorem notMem_leviRoots_empty (i : B) : δ i ∉ cs.leviRoots δ ∅ :=
  fun ⟨_, _, _, hj, _⟩ ↦ by simp at hj

/-- A root of `Δ_L` is not in `Ω̂`. -/
theorem not_mem_howlettLehrerOmegaHat {J : Set B} {j : B} (hj : j ∈ J) :
    δ j ∉ cs.howlettLehrerOmegaHat δ J :=
  fun h ↦ h.1 ⟨1, Subgroup.one_mem _, j, hj, (one_smul _ _).symm⟩

/-- For `L = T` (`J = ∅`) every simple root is in `Ω̂`. -/
theorem mem_howlettLehrerOmegaHat_empty (i : B) : δ i ∈ cs.howlettLehrerOmegaHat δ ∅ :=
  ⟨fun ⟨_, _, _, hj, _⟩ ↦ by simp at hj, 1, fun _ hj ↦ by simp at hj,
    ⟨i, (one_smul _ _).symm⟩⟩

theorem parabolicLongestElement_spec (J : Set B) (hJ : Finite (cs.parabolicSubgroup J)) :
    cs.parabolicLongestElement J hJ ∈ cs.parabolicSubgroup J ∧
      ∀ w ∈ cs.parabolicSubgroup J,
        cs.length w ≤ cs.length (cs.parabolicLongestElement J hJ) :=
  (Set.exists_max_image (cs.parabolicSubgroup J : Set W) cs.length
    (Set.toFinite (cs.parabolicSubgroup J : Set W))
    ⟨1, (cs.parabolicSubgroup J).one_mem⟩).choose_spec

/-- `w₀^∅ = 1`. -/
theorem parabolicLongestElement_empty (h : Finite (cs.parabolicSubgroup ∅)) :
    cs.parabolicLongestElement ∅ h = 1 := by
  simpa [CoxeterSystem.parabolicSubgroup] using (parabolicLongestElement_spec cs ∅ h).1

/-- `w₀^{i} = s_i`. -/
theorem parabolicLongestElement_singleton (i : B) (h : Finite (cs.parabolicSubgroup {i})) :
    cs.parabolicLongestElement {i} h = cs.simple i := by
  obtain ⟨hmem, hmax⟩ := parabolicLongestElement_spec cs {i} h
  rw [CoxeterSystem.parabolicSubgroup, Set.image_singleton] at hmem hmax
  obtain ⟨n, hn⟩ := Subgroup.mem_closure_singleton.1 hmem
  have key : ∀ n : ℤ, cs.simple i ^ n = 1 ∨ cs.simple i ^ n = cs.simple i := by
    intro n
    refine Int.induction_on n (by simp) ?_ ?_
    · intro k ih
      rcases ih with h | h <;> simp [zpow_add_one, h, cs.simple_mul_simple_self]
    · intro k ih
      rcases ih with h | h <;> simp [zpow_sub_one, h, cs.inv_simple, cs.simple_mul_simple_self]
  rcases key n with h | h
  · have := hmax _ (Subgroup.mem_closure_singleton.2 ⟨1, zpow_one _⟩)
    rw [← hn, h, cs.length_one, cs.length_simple] at this
    exact absurd this (by norm_num)
  · rw [← hn, h]

/-- For `J = ∅` and distinct simple roots, `v(α_i) = s_i`, so `α_i ∈ Ω`. -/
theorem mem_howlettLehrerOmega_empty [Finite W] (hδ : Function.Injective δ) (i : B) :
    δ i ∈ cs.howlettLehrerOmega δ ∅ := by
  refine ⟨mem_howlettLehrerOmegaHat_empty cs δ i, 1, fun _ hj ↦ by simp at hj,
    ⟨i, (one_smul _ _).symm⟩, ?_⟩
  have hJ :
      {k | δ k = (1 : W) • δ i ∨ ∃ j ∈ (∅ : Set B), δ k = (1 : W) • δ j} = {i} := by
    ext k; simp [hδ.eq_iff]
  rw [CoxeterSystem.howlettLehrerV]
  simp only [hJ]
  rw [parabolicLongestElement_empty, parabolicLongestElement_singleton]
  simp

end Roots

section A2

/-- The Coxeter group of type `A₂`. -/
abbrev WA2 : Type := (CoxeterMatrix.A (n := 2)).Group

/-- Its standard Coxeter system. -/
abbrev csA2 : CoxeterSystem (CoxeterMatrix.A (n := 2)) WA2 := CoxeterMatrix.toCoxeterSystem _

/-- The simple reflections as transpositions of `Fin 3`. -/
def permA2 (i : Fin 2) : Equiv.Perm (Fin 3) := Equiv.swap i.castSucc i.succ

theorem isLiftable_permA2 : (CoxeterMatrix.A (n := 2)).IsLiftable permA2 := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- `W(A₂) → S₃`, `s_i ↦ (i i+1)`. -/
def toPerm : WA2 →* Equiv.Perm (Fin 3) := csA2.lift ⟨permA2, isLiftable_permA2⟩

theorem toPerm_simple (i : Fin 2) : toPerm (csA2.simple i) = permA2 i :=
  csA2.lift_apply_simple isLiftable_permA2 i

/-- `W(A₂)` acts on `S₃` through `toPerm`. -/
abbrev mulActionA2 : MulAction WA2 (Equiv.Perm (Fin 3)) := MulAction.compHom _ toPerm

attribute [local instance] mulActionA2

theorem smul_def (w : WA2) (σ : Equiv.Perm (Fin 3)) : w • σ = toPerm w * σ := rfl

local notation "s" => csA2.simple

theorem braid : s 0 * s 1 * s 0 = s 1 * s 0 * s 1 := by
  have h := csA2.simple_mul_simple_pow 0 1
  have h3 : (CoxeterMatrix.A (n := 2)) 0 1 = 3 := by decide
  rw [h3, pow_three] at h
  have e0 := csA2.simple_mul_simple_self 0
  have e1 := csA2.simple_mul_simple_self 1
  calc s 0 * s 1 * s 0 = s 0 * s 1 * s 0 * ((s 1 * s 0 * s 1) * (s 1 * s 0 * s 1)⁻¹) := by
        rw [mul_inv_cancel, mul_one]
    _ = ((s 0 * s 1) * ((s 0 * s 1) * (s 0 * s 1))) * (s 1 * s 0 * s 1)⁻¹ := by group
    _ = s 1 * s 0 * s 1 := by
        rw [h, one_mul, mul_inv_rev, mul_inv_rev, csA2.inv_simple, csA2.inv_simple]; group

theorem mem_six (w : WA2) : w = 1 ∨ w = s 0 ∨ w = s 1 ∨ w = s 0 * s 1 ∨ w = s 1 * s 0 ∨
    w = s 0 * s 1 * s 0 := by
  have e0 := csA2.simple_mul_simple_self 0
  have e1 := csA2.simple_mul_simple_self 1
  have c0 : ∀ w : WA2, s 0 * (s 0 * w) = w := fun w ↦ csA2.simple_mul_simple_cancel_left 0
  have c1 : ∀ w : WA2, s 1 * (s 1 * w) = w := fun w ↦ csA2.simple_mul_simple_cancel_left 1
  refine csA2.simple_induction_left (p := fun w ↦ w = 1 ∨ w = s 0 ∨ w = s 1 ∨
    w = s 0 * s 1 ∨ w = s 1 * s 0 ∨ w = s 0 * s 1 * s 0) w (Or.inl rfl) ?_
  intro w i h
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;> rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (mul_one _))
  · exact Or.inl e0
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl (c0 _)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mul_assoc _ _ _).symm))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    simp only [mul_assoc, c0]
  · exact Or.inr (Or.inr (Or.inl (mul_one _)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inl e1
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    rw [← mul_assoc, ← braid]
  · exact Or.inr (Or.inl (c1 _))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    rw [braid]; simp only [mul_assoc, c1]

theorem toPerm_wordProd (ω : List (Fin 2)) :
    toPerm (csA2.wordProd ω) = (ω.map permA2).prod := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [csA2.wordProd_cons, map_mul, toPerm_simple, ih, List.map_cons, List.prod_cons]

theorem three_le_length_longest : 3 ≤ csA2.length (s 0 * s 1 * s 0) := by
  obtain ⟨ω, hω, hw⟩ := csA2.exists_isReduced (s 0 * s 1 * s 0)
  have hp := congrArg toPerm hw
  rw [toPerm_wordProd, map_mul, map_mul, toPerm_simple, toPerm_simple] at hp
  rw [hw, hω.eq]
  by_contra h
  rw [not_le] at h
  clear hw hω
  rcases ω with _ | ⟨i, _ | ⟨j, _ | ⟨k, ω⟩⟩⟩
  · revert hp; decide
  · clear h; revert hp; revert i; decide
  · clear h; revert hp; revert i j; decide
  · simp only [List.length_cons] at h; omega

theorem finite_WA2 : Finite WA2 :=
  Finite.of_surjective ![1, s 0, s 1, s 0 * s 1, s 1 * s 0, s 0 * s 1 * s 0] fun w ↦ by
    rcases mem_six w with h | h | h | h | h | h
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩, ⟨4, h.symm⟩,
      ⟨5, h.symm⟩]

attribute [local instance] finite_WA2

theorem toPerm_parabolicLongestElement_univ (h : Finite (csA2.parabolicSubgroup Set.univ)) :
    toPerm (csA2.parabolicLongestElement Set.univ h) = permA2 0 * permA2 1 * permA2 0 := by
  obtain ⟨-, hmax⟩ := parabolicLongestElement_spec csA2 Set.univ h
  have hg : ∀ i, s i ∈ csA2.parabolicSubgroup Set.univ :=
    fun i ↦ Subgroup.subset_closure ⟨i, trivial, rfl⟩
  have h3 := (three_le_length_longest).trans
    (hmax _ (mul_mem (mul_mem (hg 0) (hg 1)) (hg 0)))
  have l2 : ∀ i j, csA2.length (s i * s j) ≤ 2 := fun i j ↦
    (csA2.length_mul_le _ _).trans (by rw [csA2.length_simple, csA2.length_simple])
  rcases mem_six (csA2.parabolicLongestElement Set.univ h) with h | h | h | h | h | h <;>
    rw [h] at h3 ⊢
  · rw [csA2.length_one] at h3; omega
  · rw [csA2.length_simple] at h3; omega
  · rw [csA2.length_simple] at h3; omega
  · have := l2 0 1; omega
  · have := l2 1 0; omega
  · rw [map_mul, map_mul, toPerm_simple, toPerm_simple]

/-- Exclusion: `α₂ ∉ Φ_L` for `Δ_L = {α₁}` in type `A₂` (`Φ_L = {α₁}`, as `s₁ α₁ = α₁` here). -/
theorem notMem_leviRoots_A2 : permA2 1 ∉ csA2.leviRoots permA2 {0} := by
  rintro ⟨w, hw, j, hj, h⟩
  rw [Set.mem_singleton_iff] at hj; subst hj
  rw [CoxeterSystem.parabolicSubgroup, Set.image_singleton] at hw
  obtain ⟨n, rfl⟩ := Subgroup.mem_closure_singleton.1 hw
  rw [smul_def, map_zpow, toPerm_simple] at h
  have key : ∀ n : ℤ, permA2 0 ^ n = 1 ∨ permA2 0 ^ n = permA2 0 := by
    intro n
    refine Int.induction_on n (by simp) ?_ ?_
    · intro k ih
      rcases ih with h | h <;> rw [zpow_add_one, h] <;> decide
    · intro k ih
      rcases ih with h | h <;> rw [zpow_sub_one, h] <;> decide
  rcases key n with h' | h' <;> rw [h'] at h <;> revert h <;> decide

/-- `α = α₂ ∈ Ω̂` for `J = {1}` in type `A₂`. -/
theorem mem_howlettLehrerOmegaHat_A2 : permA2 1 ∈ csA2.howlettLehrerOmegaHat permA2 {0} :=
  ⟨notMem_leviRoots_A2, 1, fun j hj ↦ ⟨j, by rw [one_smul]⟩, ⟨1, by rw [one_smul]⟩⟩

/-- `α = α₂ ∉ Ω` for `J = {1}` in type `A₂`: the only admissible `w` acts trivially, and
`v(α) = s₁ · s₁s₂s₁ = s₂s₁` has order `3`. -/
theorem not_mem_howlettLehrerOmega_A2 : permA2 1 ∉ csA2.howlettLehrerOmega permA2 {0} := by
  rintro ⟨-, w, hJ, ⟨i, hi⟩, hv⟩
  obtain ⟨j, hj⟩ := hJ 0 rfl
  rw [smul_def] at hi hj
  have hw : toPerm w = 1 := by
    clear hv; generalize toPerm w = σ at hi hj; revert σ i j; decide
  have hJ' : {k | permA2 k = w • permA2 1 ∨
      ∃ j ∈ ({0} : Set (Fin 2)), permA2 k = w • permA2 j} = Set.univ := by
    ext k; simp only [smul_def, hw, one_mul, Set.mem_singleton_iff, exists_eq_left,
      Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    fin_cases k <;> simp
  have := congrArg toPerm hv
  rw [CoxeterSystem.howlettLehrerV] at this
  simp only [hJ'] at this
  rw [parabolicLongestElement_singleton, map_pow, map_mul,
    map_mul, map_mul, map_inv, hw, toPerm_parabolicLongestElement_univ, toPerm_simple,
    map_one] at this
  revert this; decide

end A2

/-- Degrees `1` and `2` (the principal series of `GL₂(𝔽₂) ≅ S₃`): `p = 2`. -/
theorem characterDegreeRatio_one_two :
    characterDegreeRatio ℚ ({fun _ ↦ 1, fun _ ↦ 2} : Set (Unit → ℚ)) = 2 := by
  have hD : {d : ℕ | ∃ χ ∈ ({fun _ ↦ 1, fun _ ↦ 2} : Set (Unit → ℚ)), χ 1 = d} =
      {1, 2} := by
    ext d
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      Set.mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · left; exact_mod_cast h.symm
      · right; exact_mod_cast h.symm
    · rintro (rfl | rfl)
      · left; norm_num
      · right; norm_num
  rw [characterDegreeRatio, hD, csSup_pair, csInf_pair, sup_eq_right.2 (by norm_num),
    inf_eq_left.2 (by norm_num)]
  norm_num

/-- A single degree gives ratio `1`. -/
theorem characterDegreeRatio_singleton :
    characterDegreeRatio ℚ ({fun _ ↦ 3} : Set (Unit → ℚ)) = 1 := by
  have hD : {d : ℕ | ∃ χ ∈ ({fun _ ↦ 3} : Set (Unit → ℚ)), χ 1 = d} = {3} := by
    ext d
    simp only [Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
    constructor
    · intro h; exact_mod_cast h.symm
    · rintro rfl; norm_num
  rw [characterDegreeRatio, hD, csSup_singleton, csInf_singleton]
  norm_num

/-- The empty series (`λ = 0`) gives `p = 0`. -/
theorem howlettLehrerDegreeRatio_zero {G : Type} [Group G] [Fintype G] (U L : Subgroup G) :
    howlettLehrerDegreeRatio ℂ U L 0 = 0 := by
  rw [howlettLehrerDegreeRatio, harishChandraSeries_zero]
  simp [characterDegreeRatio]

/-- `L = G` commutative, `U = 1`, `λ = 1`: the series is `{1}`, so `p = 1/1 = 1`. -/
theorem howlettLehrerDegreeRatio_top_one {G : Type} [CommGroup G] [Fintype G] :
    howlettLehrerDegreeRatio ℂ (⊥ : Subgroup G) ⊤ (fun _ ↦ 1) = 1 := by
  have hD : {d : ℕ | ∃ χ ∈ ({fun _ ↦ (1 : ℂ)} : Set (G → ℂ)), χ 1 = d} = {1} := by
    ext d
    simp only [Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
    constructor
    · intro h; exact_mod_cast h.symm
    · rintro rfl; norm_num
  rw [howlettLehrerDegreeRatio, harishChandraSeries_top_one, characterDegreeRatio, hD,
    csSup_singleton, csInf_singleton]
  norm_num

section Hecke
variable {B R C E : Type} [Group R] [Group C] {M : CoxeterMatrix B} (cs : CoxeterSystem M R)
  (φ : C →* MulAut R) [AddCommGroup E] [Module ℂ E]

theorem reducedWord_simple (i : B) :
    ∃ j, Classical.choose (cs.exists_isReduced (cs.simple i)) = [j] ∧
      cs.simple j = cs.simple i := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (cs.simple i))
  generalize Classical.choose (cs.exists_isReduced (cs.simple i)) = ω at hred hprod ⊢
  have hlen : ω.length = 1 := by rw [← hred.eq, ← hprod, cs.length_simple]
  rcases ω with _ | ⟨j, _ | ⟨k, l⟩⟩
  · simp at hlen
  · exact ⟨j, rfl, by simpa using hprod.symm⟩
  · simp at hlen

theorem reducedWord_one : Classical.choose (cs.exists_isReduced (1 : R)) = [] := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (1 : R))
  generalize Classical.choose (cs.exists_isReduced (1 : R)) = ω at hred hprod ⊢
  have hlen : ω.length = 0 := by rw [← hred.eq, ← hprod, cs.length_one]
  rcases ω with _ | ⟨j, l⟩
  · rfl
  · simp at hlen

theorem reducedWord_of_eq {x : R} {i : B} (hx : x = cs.simple i) :
    ∃ j, Classical.choose (cs.exists_isReduced x) = [j] ∧ cs.simple j = cs.simple i := by
  subst hx; exact reducedWord_simple cs i

theorem reducedWord_eq_nil {x : R} (hx : x = 1) :
    Classical.choose (cs.exists_isReduced x) = [] := by
  subst hx; exact reducedWord_one cs

/-- `T_{x s_α} = T_x T_{s_α}` for `x ∈ C(λ)`, `T_x = √(ind(x)) B_x`,
`T_{s_α} = ε_{α,λ} √(ind(s_α) p_{α,λ}) B_{s_α}`. -/
theorem heckeTBasis_inr_mul_inl (F : Submodule ℂ E) (Bw : R ⋊[φ] C → Module.End ℂ E)
    (ind : R ⋊[φ] C → ℕ) (p : R → ℝ) (c : C) (i : B) :
    cs.heckeTBasis φ F Bw ind p (inr c * inl (cs.simple i)) =
      ((Real.sqrt (ind (inr c)) : ℂ) • Bw (inr c)) *
        ((((Module.End.quadraticRelationSign F (Bw (inl (cs.simple i))) : ℤ) : ℂ) *
          (Real.sqrt (ind (inl (cs.simple i)) * p (cs.simple i)) : ℂ)) •
            Bw (inl (cs.simple i))) := by
  have h2 : φ (inr c * inl (cs.simple i) : R ⋊[φ] C).right⁻¹
      (inr c * inl (cs.simple i) : R ⋊[φ] C).left = cs.simple i := by simp
  obtain ⟨j, hj, hs⟩ := reducedWord_of_eq cs h2
  have h1 : (inr c * inl (cs.simple i) : R ⋊[φ] C).right = c := by simp
  rw [CoxeterSystem.heckeTBasis, hj, h1]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hs]

/-- `T_x = √(ind(x)) B_x` for `x ∈ C(λ)`. -/
theorem heckeTBasis_inr (F : Submodule ℂ E) (Bw : R ⋊[φ] C → Module.End ℂ E)
    (ind : R ⋊[φ] C → ℕ) (p : R → ℝ) (c : C) :
    cs.heckeTBasis φ F Bw ind p (inr c) = (Real.sqrt (ind (inr c)) : ℂ) • Bw (inr c) := by
  have h2 : φ (inr c : R ⋊[φ] C).right⁻¹ (inr c : R ⋊[φ] C).left = 1 := by simp
  rw [CoxeterSystem.heckeTBasis, reducedWord_eq_nil cs h2]
  simp

open ComplementaryLemmas.SignSeries in
/-- In `SL₂(3)` the sign character of the split torus has the relative Weyl group `C(λ)` of order two.
Its generator `x` is given by an element of order four, with `ind(x) = 3`, and `T_x² = 1` on the induced
representation: the `T_x` multiply like the elements of `C(λ)`. -/
theorem heckeTBasis_signSeries [Fintype unipotent] (cs : CoxeterSystem M R) (φ : C →* MulAut R)
    (F : Submodule ℂ (SLTwoThree → ℂ)) (p : R → ℝ) (x : C) {f : SLTwoThree → ℂ}
    (hf : f ∈ Representation.harishChandraInduced sign unipotent) :
    (cs.heckeTBasis φ F
        (fun _ ↦ Representation.harishChandraBasisEndo extension unipotent simple)
        (fun _ ↦ Subgroup.unipotentIndex unipotent weyl weyl) p (inr x) ^ 2) f = f := by
  have h3 : (Real.sqrt 3 : ℂ) * Real.sqrt 3 = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [heckeTBasis_inr, unipotentIndex_weyl, pow_two, Module.End.mul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, basisEndo_basisEndo hf, smul_smul, smul_smul]
  norm_num [h3]

/-- `p_1 = 1`. -/
theorem inversionParameter_one (p : R → ℝ) : cs.inversionParameter φ p 1 = 1 := by
  have h : {t | cs.IsReflection t ∧
      cs.length (φ (1 : R ⋊[φ] C).right⁻¹ (1 : R ⋊[φ] C).left * t) <
        cs.length (φ (1 : R ⋊[φ] C).right⁻¹ (1 : R ⋊[φ] C).left)} = ∅ := by
    ext t; simp
  rw [CoxeterSystem.inversionParameter, h, finprod_mem_empty]

/-- `p_{s_α} = p_α`. -/
theorem inversionParameter_simple (p : R → ℝ) (i : B) :
    cs.inversionParameter φ p (inl (cs.simple i)) = p (cs.simple i) := by
  have h : {t | cs.IsReflection t ∧
      cs.length (φ (inl (cs.simple i) : R ⋊[φ] C).right⁻¹
        (inl (cs.simple i) : R ⋊[φ] C).left * t) <
      cs.length (φ (inl (cs.simple i) : R ⋊[φ] C).right⁻¹
        (inl (cs.simple i) : R ⋊[φ] C).left)} =
      {cs.simple i} := by
    ext t
    simp only [SemidirectProduct.right_inl, SemidirectProduct.left_inl, inv_one, map_one,
      MulAut.one_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff, cs.length_simple,
      Nat.lt_one_iff, cs.length_eq_zero_iff]
    constructor
    · rintro ⟨-, h⟩
      calc t = cs.simple i * (cs.simple i * t) := by
            rw [← mul_assoc, cs.simple_mul_simple_self, one_mul]
        _ = cs.simple i := by rw [h, mul_one]
    · rintro rfl; exact ⟨cs.isReflection_simple i, cs.simple_mul_simple_self i⟩
  rw [CoxeterSystem.inversionParameter, h, finprod_mem_singleton]

end Hecke

section GroupAlgebra
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
/-- `τ(x)` is the coefficient of `1`, the trace of the group algebra. -/
theorem symmetrisingTrace_groupAlgebra (x : MonoidAlgebra ℚ G) :
    (MonoidAlgebra.basis G ℚ).symmetrisingTrace x = x.coeff 1 := rfl

omit [Fintype G] in
/-- `τ(g) = 0` for `g ≠ 1`. -/
theorem symmetrisingTrace_single {g : G} (hg : g ≠ 1) :
    (MonoidAlgebra.basis G ℚ).symmetrisingTrace (MonoidAlgebra.single g 1) = 0 := by
  rw [symmetrisingTrace_groupAlgebra, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hg]

omit [Fintype G] [DecidableEq G] in
theorem traceBilin_apply (x y : MonoidAlgebra ℚ G) :
    (MonoidAlgebra.basis G ℚ).traceBilin x y = (x * y).coeff 1 := rfl

variable (hB : (MonoidAlgebra.basis G ℚ).traceBilin.Nondegenerate)

/-- `T^∨_g = T_{g⁻¹}` (all `p_w = 1`). -/
theorem dualHeckeBasis_groupAlgebra (g : G) :
    (MonoidAlgebra.basis G ℚ).dualHeckeBasis hB g =
      MonoidAlgebra.single g⁻¹ 1 := by
  refine LinearMap.ker_eq_bot.mp hB.ker_eq_bot
    ((MonoidAlgebra.basis G ℚ).ext fun j ↦ ?_)
  rw [Module.Basis.dualHeckeBasis, LinearMap.BilinForm.apply_dualBasis_left, traceBilin_apply,
    MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases h : j = g
  · subst h; simp
  · simp [h, Ne.symm h, inv_mul_eq_one]

/-- The trivial character (augmentation) of `ℚ[G]`. -/
abbrev augmentation : MonoidAlgebra ℚ G →ₗ[ℚ] ℚ :=
  (MonoidAlgebra.lift ℚ ℚ G (1 : G →* ℚ)).toLinearMap

omit [Fintype G] [DecidableEq G] in
theorem augmentation_one : augmentation (G := G) 1 = 1 := by simp

omit [Fintype G] [DecidableEq G] in
theorem augmentation_single (g : G) : augmentation (MonoidAlgebra.single g (1 : ℚ)) = 1 := by
  simp [MonoidAlgebra.lift_single]

theorem sum_aug_dual (c : ℚ) :
    ∑ w, (c • augmentation (G := G)) ((MonoidAlgebra.basis G ℚ) w) *
      (c • augmentation (G := G)) ((MonoidAlgebra.basis G ℚ).dualHeckeBasis
        hB w) = c * c * Fintype.card G := by
  simp [dualHeckeBasis_groupAlgebra hB, Finset.sum_const, mul_comm]

/-- The Schur element of the trivial character of `ℚ[G]` is `|G|`. -/
theorem schurElement_augmentation :
    (MonoidAlgebra.basis G ℚ).schurElement hB augmentation =
      Fintype.card G := by
  have h := sum_aug_dual hB 1
  simp only [one_smul, one_mul] at h
  rw [Module.Basis.schurElement, h, augmentation_one, div_one]

/-- The Schur element of `2·1_G` (character of a non-simple module) is `2|G|`: the division by
`η(1)` matters. -/
theorem schurElement_two_augmentation :
    (MonoidAlgebra.basis G ℚ).schurElement hB ((2 : ℚ) • augmentation) =
      2 * Fintype.card G := by
  rw [Module.Basis.schurElement, sum_aug_dual hB, LinearMap.smul_apply, augmentation_one,
    smul_eq_mul]
  ring

/-- `e_{1_G} = |G|⁻¹ Σ_g g`. -/
theorem centralPrimitiveIdempotent_augmentation :
    (MonoidAlgebra.basis G ℚ).centralPrimitiveIdempotent hB augmentation =
      (Fintype.card G : ℚ)⁻¹ • ∑ g : G, MonoidAlgebra.single g 1 := by
  rw [Module.Basis.centralPrimitiveIdempotent, schurElement_augmentation hB]
  congr 1
  simp only [dualHeckeBasis_groupAlgebra hB, MonoidAlgebra.basis_apply, augmentation_single,
    one_smul]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ rfl

end GroupAlgebra

/-- The sign character of `ℤ/2`. -/
def signZ2 : Multiplicative (ZMod 2) →* ℚ where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    have h : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp <;> decide

/-- The sign character of `ℚ[ℤ/2]`. -/
abbrev signAlg : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ :=
  (MonoidAlgebra.lift ℚ ℚ _ signZ2).toLinearMap

/-- `e_{sgn} = (1 - g)/2` in `ℚ[ℤ/2] = ℚ[⟨g⟩]`: the second primitive idempotent. -/
theorem centralPrimitiveIdempotent_sign
    (hB : (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ).traceBilin.Nondegenerate) :
    (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ).centralPrimitiveIdempotent hB signAlg =
      (2 : ℚ)⁻¹ • (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) (1 : ℚ) -
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1) := by
  have hne : (1 : Multiplicative (ZMod 2)) ≠ .ofAdd 1 := fun h ↦ by
    have := congrArg Multiplicative.toAdd h; simp at this
  have hall : ∀ x : Multiplicative (ZMod 2), x ≠ 1 ∧ x ≠ .ofAdd 1 → False := by
    intro x hx
    obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = x := ⟨x.toAdd, rfl⟩
    fin_cases a
    exacts [hx.1 rfl, hx.2 rfl]
  have hinv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = .ofAdd 1 := rfl
  have hsg : signZ2 (.ofAdd 1) = -1 := by simp [signZ2]
  rw [Module.Basis.centralPrimitiveIdempotent, Module.Basis.schurElement,
    Fintype.sum_eq_add _ _ hne fun x hx ↦ (hall x hx).elim,
    Fintype.sum_eq_add _ _ hne fun x hx ↦ (hall x hx).elim]
  simp only [dualHeckeBasis_groupAlgebra hB, MonoidAlgebra.basis_apply, inv_one, hinv,
    AlgHom.toLinearMap_apply, MonoidAlgebra.lift_single, one_smul,
    map_one, hsg, MonoidAlgebra.one_def]
  rw [sub_eq_add_neg, neg_one_smul]
  norm_num

/-- `(a, a') ↦ τ(a a')`, not `τ(a' a)`: for the basis of `ℚ[S₃]` re-indexed so that `τ`
reads the coefficient of `g = (0 1)`, `τ((0 2) · (0 2)(0 1)) = 1` while
`(0 2)(0 1)(0 2) ≠ g`. -/
theorem traceBilin_reindex_perm :
    ((MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℚ).reindex
        (Equiv.mulRight (Equiv.swap (0 : Fin 3) 1)⁻¹)).traceBilin
      (MonoidAlgebra.single (Equiv.swap 0 2) 1)
      (MonoidAlgebra.single (Equiv.swap 0 2 * Equiv.swap 0 1) 1) = 1 := by
  simp only [Module.Basis.traceBilin, Module.Basis.symmetrisingTrace, LinearMap.compr₂_apply,
    LinearMap.mul_apply', Module.Basis.coord_apply, Module.Basis.repr_reindex_apply,
    MonoidAlgebra.single_mul_single, one_mul]
  rw [Equiv.swap_mul_self_mul, Equiv.mulRight_symm, Equiv.coe_mulRight]
  simp only [one_mul, inv_inv]
  simp [MonoidAlgebra.basis]

section Counit
variable {C : Type} [Category C] [MonoidalCategory C] {S : Type} {X : S → C} {Y : C}

/-- The empty expression: `ε̂_∅ = 𝟙_{T̃_∅}`. -/
theorem expressionCounit_nil (ε : ∀ s, X s ⟶ Y) :
    expressionCounit ε [] = 𝟙 (𝟙_ C) := rfl

/-- One letter: `ε̂_{(s)} = ε̂_s ⋆ 𝟙_{T̃_∅}` (right-nested convolution). -/
theorem expressionCounit_singleton (ε : ∀ s, X s ⟶ Y) (s : S) :
    expressionCounit ε [s] = ε s ⊗ₘ 𝟙 (𝟙_ C) := rfl

/-- Two letters, in the order of the expression: `ε̂_{(s,t)} = ε̂_s ⋆ (ε̂_t ⋆ 𝟙)`. -/
theorem expressionCounit_pair (ε : ∀ s, X s ⟶ Y) (s t : S) :
    expressionCounit ε [s, t] = ε s ⊗ₘ (ε t ⊗ₘ 𝟙 (𝟙_ C)) := rfl

/-- Identity counits give the identity: `ε̂_ω = 𝟙` when every `ε_s = 𝟙_Y`. -/
theorem expressionCounit_id (ω : List S) :
    expressionCounit (X := fun _ ↦ Y) (fun _ ↦ 𝟙 Y) ω = 𝟙 _ := by
  induction ω with
  | nil => rfl
  | cons s ω ih => simp only [expressionCounit, ih, id_tensorHom_id]; rfl

end Counit

/-- In `Type` (`⊗ = ×`), `ε̂_{(a,b)}(x, (y, ∗)) = (ε_a x, (ε_b y, ∗))`: the `i`-th
letter of the expression acts on the `i`-th factor, in order. -/
theorem expressionCounit_types (x y : Bool) :
    expressionCounit (C := Type) (X := fun _ : Bool ↦ Bool) (Y := Bool)
      (fun s ↦ if s then TypeCat.ofHom not else 𝟙 Bool) [true, false]
      ((x, (y, PUnit.unit)) : Bool × (Bool × PUnit)) =
      ((!x, (y, PUnit.unit)) : Bool × (Bool × PUnit)) :=
  rfl

theorem X_add_one_ne_zero : (X + 1 : ℚ[X]) ≠ 0 := fun h ↦ by
  have := congrArg (coeff · 0) h; simp at this

/-- `(X(X+1))_{X'} = X + 1`. -/
theorem xPrimePart_X_mul : xPrimePart (X * (X + 1) : ℚ[X]) = X + 1 := by
  rw [xPrimePart, natTrailingDegree_mul X_ne_zero X_add_one_ne_zero, natTrailingDegree_X,
    natTrailingDegree_eq_zero.2 (Or.inr (by simp)), add_zero, pow_one,
    mul_divByMonic_cancel_left _ monic_X]

theorem gl2_quotient : (X * (X - 1) ^ 2 * (X + 1) : ℚ[X]) / (X - 1) ^ 2 = X * (X + 1) := by
  have h : (X - 1 : ℚ[X]) ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using X_sub_C_ne_zero (1 : ℚ))
  rw [show (X * (X - 1) ^ 2 * (X + 1) : ℚ[X]) = (X - 1) ^ 2 * (X * (X + 1)) by ring,
    mul_div_cancel_left₀ _ h]

/-- `s = 1` (`C_{G*}(1) = G*`): `f_χ = f_{Ψ(χ)}`. -/
theorem jordanDegreePolynomial_self {E Uch : Type} (P : ℚ[X]) (hP : P ≠ 0) (Ψ : E → Uch)
    (f : Uch → ℚ[X]) (χ : E) : jordanDegreePolynomial P P Ψ f χ = f (Ψ χ) := by
  rw [jordanDegreePolynomial, EuclideanDomain.div_self hP, xPrimePart, natTrailingDegree_one,
    pow_zero, divByMonic_one, one_mul]

/-- `GL₂`, `s` regular in the split torus (`|G_s| = (X-1)²`): `f_χ = X + 1`, the degree of
`±R_T^G(θ)`. -/
theorem jordanDegreePolynomial_gl2 {E Uch : Type} (Ψ : E → Uch) (χ : E) :
    jordanDegreePolynomial (X * (X - 1) ^ 2 * (X + 1)) ((X - 1) ^ 2) Ψ (fun _ ↦ 1) χ =
      X + 1 := by
  rw [jordanDegreePolynomial, gl2_quotient, xPrimePart_X_mul, mul_one]

open HopfAlgebra ComplementaryLemmas in
/-- `f_χ(q) = χ(1)` for `χ` in the Lusztig series `E(G,s)`, with `Ψ` the inverse of a Jordan
decomposition that satisfies Lusztig's formula for the degrees, given `f_λ(q) = λ(1)` on the unipotent
characters of the centraliser `C` of `s` and `(|G|/|G_s|)_{X'}(q) · |C^F|_{p'} = |G^F|_{p'}`. -/
theorem test_jordanDegreePolynomial {k : Type u} [Field k] [IsAlgClosed k] {H H' : Type u}
    [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] {ι X' Y : Type u} [Finite ι]
    [AddCommGroup X'] [AddCommGroup Y] [Module.Finite ℤ X'] [Module.Finite ℤ Y]
    {𝒢 : ReductiveGroupWithFrobenius k H ι X' Y} {𝒢' : ReductiveGroupWithFrobenius k H' ι Y X'}
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] (D : DeligneLusztigDatum 𝒢 𝒢' K)
    [Finite ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _))]
    (s : (pointsEnd 𝒢'.frobenius k).eqLocus (MonoidHom.id _))
    [Finite (((pointsEnd 𝒢'.frobenius k).centralizerRestrict s).eqLocus (MonoidHom.id _))]
    (J : D.JordanDecomposition s)
    (hJ : ∀ l, (J.toEquiv l).1 1 * ((ordCompl[ringChar k] (Nat.card
        (((pointsEnd 𝒢'.frobenius k).centralizerRestrict s).eqLocus (MonoidHom.id _))) : ℕ) : K) =
      ((ordCompl[ringChar k] (Nat.card
        ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _))) : ℕ) : K) * l.1 1)
    (q : ℚ) (orderG orderC : ℚ[X])
    (f : centralizerUnipotentCharacters 𝒢'.frobenius s K → ℚ[X])
    (hf : ∀ l, (((f l).eval q : ℚ) : K) = l.1 1)
    (hX : ((((orderG / orderC).xPrimePart).eval q : ℚ) : K) *
        ((ordCompl[ringChar k] (Nat.card
          (((pointsEnd 𝒢'.frobenius k).centralizerRestrict s).eqLocus (MonoidHom.id _))) : ℕ) : K) =
      ((ordCompl[ringChar k] (Nat.card
        ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _))) : ℕ) : K))
    (χ : D.lusztigSeries (ConjClasses.mk s)) :
    (((jordanDegreePolynomial orderG orderC J.toEquiv.symm f χ).eval q : ℚ) : K) = χ.1 1 := by
  obtain ⟨l, rfl⟩ := J.toEquiv.surjective χ
  have hc : ((ordCompl[ringChar k] (Nat.card
      (((pointsEnd 𝒢'.frobenius k).centralizerRestrict s).eqLocus (MonoidHom.id _))) : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.ordCompl_pos _ Nat.card_pos.ne').ne'
  apply mul_right_cancel₀ hc
  rw [hJ l, jordanDegreePolynomial, Equiv.symm_apply_apply, eval_mul, Rat.cast_mul, hf,
    ← hX]
  ring

/-- `L = G`, `D_χ = 1`: `f'_χ = f_λ`. -/
theorem harishChandraDegreeFunction_self (P f : ℚ[X]) (hP : P ≠ 0) :
    harishChandraDegreeFunction P P f 1 = algebraMap ℚ[X] (RatFunc ℚ) f := by
  rw [harishChandraDegreeFunction, EuclideanDomain.div_self hP, xPrimePart, natTrailingDegree_one,
    pow_zero, divByMonic_one, map_one, inv_one, one_mul, one_mul]

/-- Steinberg character of `GL₂` (`L = T`, `f_λ = 1`, Schur element `1 + X⁻¹`):
`f'_χ = X`. -/
theorem harishChandraDegreeFunction_steinberg :
    harishChandraDegreeFunction (X * (X - 1) ^ 2 * (X + 1)) ((X - 1) ^ 2) 1
      (1 + RatFunc.X⁻¹) = RatFunc.X := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hX1 : (RatFunc.X + 1 : RatFunc ℚ) ≠ 0 := by
    have := RatFunc.algebraMap_ne_zero X_add_one_ne_zero
    rwa [map_add, RatFunc.algebraMap_X, map_one] at this
  have h1 : (1 : RatFunc ℚ) + RatFunc.X⁻¹ = (RatFunc.X + 1) * RatFunc.X⁻¹ := by
    rw [add_mul, one_mul, mul_inv_cancel₀ hX, add_comm]
  rw [harishChandraDegreeFunction, gl2_quotient, xPrimePart_X_mul, map_add, RatFunc.algebraMap_X,
    map_one, mul_one, h1, mul_inv, inv_inv, mul_inv_cancel_left₀ hX1]

end HarishChandraSanity
