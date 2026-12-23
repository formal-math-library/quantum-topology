/-
Tests for the signs of framed links that change when a crossing is smoothed.
-/
import Canon.Published2.SkeinSign.Basic
import Canon.Lemmas.Links2.SkeinSign.Converse
import Canon.Lemmas.Links2.SkeinSign.LinkingSign
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.Kink.Triple
import Canon.Lemmas.Skein.LinkingSign.Sign
import Canon.Lemmas.Skein.SignHom

/-!
# Tests for signs of framed links

For sign functions:

* The sign of the theorem: a multiplicative function with the values `1` and `-1` is a sign function
  exactly when `[L] ↦ s(L) [L]` defines a linear map between the skein modules at `A = 1` and
  `A = -1`.
* The sign of a link is `(-1) ^ ∑ Spin(K)` over its components `K`.
* Every connected oriented 3-manifold has a sign function; the constant `1` is none, and neither is
  the opposite of a sign function, since it is not multiplicative.

For Barrett signs:

* Barrett's theorem and its converse: the Barrett signs of a connected 3-manifold are the sign
  functions.
* Existence: every spin structure has exactly one sign, and every connected oriented 3-manifold has
  a Barrett sign.
* Values: the empty link and the trivial framed knot have sign `1`, and the kink of `ℝ³`, the
  trivial knot with one twist of its framing, has sign `-1`.
* In `ℝ³` there is exactly one Barrett sign, the parity of the total self-linking number.
* Change of the spin structure: two Barrett signs differ by a character of the fundamental group.
-/

namespace Published2.SkeinSign.Sanity

open scoped Manifold ContDiff
open Module Skein Published2.Links.FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-! ### Sign functions -/

variable [T2Space M] {s : FramedLink I M → ℤˣ}

/-- The empty link has sign `1`. -/
theorem sign_empty (hs : IsSignFunction o s) : s ∅ = 1 :=
  left_eq_mul.1 (hs.eq_mul_of_union ∅ ∅ ∅ (by simp) (by simp))

/-- The opposite of a sign function is none. -/
theorem not_isSignFunction_neg (hs : IsSignFunction o s) : ¬ IsSignFunction o fun L => -s L :=
  fun h => by
    have e := sign_empty h
    rw [sign_empty hs] at e
    exact absurd e (by decide)

/-- The sign of a framed link is `(-1) ^ ∑ Spin(K)`, over its components `K`, for a function `Spin`
on the framed knots with values in `ℤ/2`. -/
theorem exists_eq_neg_one_pow_sum (hs : IsSignFunction o s) :
    ∃ spin : FramedLink I M → ZMod 2, ∀ (L : FramedLink I M) (n : ℕ) (b : Fin n → ℝ × ℝ → M)
      (hb : IsBandFamily I b), (L : Set M) = bandSet b →
        s L = (-1) ^ (∑ i, spin (knotOf hb i)).val := by
  have key (u : ℤˣ) : ∃ z : ZMod 2, u = (-1) ^ z.val := by
    rcases Int.units_eq_one_or u with rfl | rfl
    exacts [⟨0, by decide⟩, ⟨1, by decide⟩]
  have hadd : ∀ x y : ZMod 2, (-1 : ℤˣ) ^ (x + y).val = (-1) ^ x.val * (-1) ^ y.val := by decide
  choose spin hspin using fun L => key (s L)
  refine ⟨spin, fun L n b hb hL => ?_⟩
  rw [apply_eq_prod hs.eq_mul_of_union hb hL, Finset.prod_congr rfl fun i _ => hspin (knotOf hb i)]
  generalize (Finset.univ : Finset (Fin n)) = t
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, hadd, ih]

variable [ConnectedSpace M]

/-- Every connected oriented 3-manifold has a sign function. -/
theorem exists_isSignFunction [SecondCountableTopology M] (o : Manifold.Orientation I M)
    (hE : finrank ℝ E = 3) : ∃ s : FramedLink I M → ℤˣ, IsSignFunction o s := by
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := exists_sign_framedLink o hE
  exact ⟨s, h₁, h₂, h₃, h₄⟩

/-- **The signs of Barrett's theorem.** A function `s` with the values `1` and `-1` on the framed
links of a connected oriented 3-manifold that is multiplicative for disjoint unions is a sign
function exactly when `[L] ↦ s(L) [L]` defines a linear map from the skein module at `A = 1` to the
one at `A = -1`, here over the field with three elements. -/
theorem isSignFunction_iff_exists_linearMap
    (hu : ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
      (L'' : Set M) = (L : Set M) ∪ (L' : Set M) → s L'' = s L * s L') :
    IsSignFunction o s ↔ ∃ φ : SkeinModule o (ZMod 3) 1 →ₗ[ZMod 3] SkeinModule o (ZMod 3) (-1),
      ∀ L, φ (SkeinModule.mk o _ 1 L) = ((s L : ℤ) : ZMod 3) • SkeinModule.mk o _ (-1) L := by
  constructor
  · intro h
    exact ⟨SkeinModule.signMap o _ 1 s h.eq_of_isotopic h.eq_neg_of_smoothing h.eq_of_trivialUnion
      (-1) rfl, SkeinModule.signMap_mk o _ 1 s _ _ _ (-1) rfl⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨T, hT⟩ := FramedLink.exists_linearMap_characterValue o x 1
    have hT1 (L : FramedLink I M) : T (SkeinModule.mk o _ (-1) L) = 1 := by
      obtain ⟨n, c, γ, hc, hγ⟩ := L.exists_hasCores_forall_representsLoop x
      rw [hT, hc.characterValue_eq hγ]
      simp
    have hF (L : FramedLink I M) : T (φ (SkeinModule.mk o _ 1 L)) = ((s L : ℤ) : ZMod 3) := by
      rw [hφ, map_smul, hT1, smul_eq_mul, mul_one]
    have hinj {u v : ℤˣ} (h : ((u : ℤ) : ZMod 3) = ((v : ℤ) : ZMod 3)) : u = v :=
      FramedLink.units_eq_of_cast_zmod_three_eq h
    refine ⟨fun L L' h => hinj ?_, fun L L₀ L₁ h => ?_, fun L L' h => hinj ?_, hu⟩
    · rw [← hF, ← hF, SkeinModule.mk_eq_of_isotopic o _ 1 h]
    · have hr := congrArg (T ∘ φ) (SkeinModule.mk_skeinTriple o (ZMod 3) 1 h)
      simp only [Function.comp_apply, map_add, map_smul, hF] at hr
      rcases Int.units_eq_one_or (s L) with hp | hp <;>
        rcases Int.units_eq_one_or (s L₀) with h₀ | h₀ <;>
        rcases Int.units_eq_one_or (s L₁) with h₁ | h₁ <;>
        rw [hp, h₀, h₁] at hr <;> simp only [hp, h₀, h₁] <;>
        first | decide | exact absurd hr (by decide)
    · have hr := congrArg (T ∘ φ) (SkeinModule.mk_trivialUnion o (ZMod 3) 1 h)
      simp only [Function.comp_apply, map_neg, map_smul, hF] at hr
      rw [hr]
      rcases Int.units_eq_one_or (s L) with hp | hp <;> rw [hp] <;> decide

/-! ### Barrett signs -/

/-- **Barrett's theorem and its converse.** The Barrett signs of a connected oriented 3-manifold are
the sign functions. -/
theorem isBarrettSign_iff_isSignFunction (hE : finrank ℝ E = 3) :
    IsBarrettSign o s ↔ IsSignFunction o s :=
  isBarrettSign_iff hE.symm

/-- Every spin structure `σ` has exactly one sign: there is one function on the framed links with
the value `ε` on the link of any bands of sign `ε`. -/
theorem existsUnique_sign (hE : finrank ℝ E = 3) {p₀ : Manifold.OrientedFrameBundle o}
    (σ : Manifold.SpinStructureB o p₀) :
    ∃! s : FramedLink I M → ℤˣ, ∀ (L : FramedLink I M) (n : ℕ) (b : Fin n → ℝ × ℝ → M) (ε : ℤˣ),
      (L : Set M) = bandSet b → IsSpinSign σ b ε → s L = ε := by
  refine ⟨spinSign σ, fun L n b ε hL h => ((isSpinSign_iff_eq_spinSign hE.symm h.1 hL ε).1 h).symm,
    fun s hs => funext fun L => ?_⟩
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  exact hs L n b _ hL (isSpinSign_spinSign hE.symm hb hL)

/-- Every connected oriented 3-manifold has a Barrett sign. -/
theorem exists_isBarrettSign [SecondCountableTopology M] (o : Manifold.Orientation I M)
    (hE : finrank ℝ E = 3) : ∃ s : FramedLink I M → ℤˣ, IsBarrettSign o s := by
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := exists_sign_framedLink o hE
  exact ⟨s, (isBarrettSign_iff hE.symm).2 ⟨h₁, h₂, h₃, h₄⟩⟩

/-- The empty link has sign `1`. -/
theorem empty (hs : IsBarrettSign o s) : s ∅ = 1 :=
  sign_empty hs.isSignFunction

/-- The trivial framed knot has sign `1`. -/
theorem trivialKnot (hs : IsBarrettSign o s) {O : FramedLink I M} (hO : IsTrivialUnion o ∅ O) :
    s O = 1 :=
  (hs.isSignFunction.eq_of_trivialUnion ∅ O hO).trans (empty hs)

/-- **Change of the spin structure.** The products of a Barrett sign `s` with the values of the
characters `π₁(M, x) → {1, -1}` on the core curves are exactly the Barrett signs. -/
theorem isBarrettSign_iff_exists_characterValue (hs : IsBarrettSign o s) (x : M)
    {t : FramedLink I M → ℤˣ} : IsBarrettSign o t ↔
      ∃ α : FundamentalGroup M x →* ℤˣ, ∀ L, t L = s L * L.characterValue x α :=
  hs.iff_exists_characterValue x

/-! ### Three-space -/

section Euclidean

open Skein.Kink

/-- The kink of `ℝ³`, the trivial knot with one twist of its framing, has sign `-1`. -/
theorem kink {s : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) → ℤˣ}
    (hs : IsBarrettSign (Manifold.Orientation.euclidean 3) s) : s Skein.Kink.kink = -1 := by
  have h := (hs.isSignFunction.eq_neg_of_smoothing _ _ _ isSkeinTriple_kink).2
  rw [hs.isSignFunction.eq_of_isotopic _ _ isotopic_kinkInfty,
    trivialKnot hs isTrivialUnion_roundRing] at h
  rw [h, neg_neg]

/-- The constant function `1` is no sign function of the framed links of `ℝ³`. -/
theorem not_isSignFunction_one :
    ¬ IsSignFunction (Manifold.Orientation.euclidean 3)
      fun _ : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) => (1 : ℤˣ) :=
  fun h => absurd (h.eq_neg_of_smoothing _ _ _ isSkeinTriple_kink).1 (by decide)

/-- A sign function of `ℝ³` with the value `1` on the empty link is the Kauffman bracket at `A = 1`,
modulo `3`. -/
private theorem cast_eq_bracket
    {s : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) → ℤˣ}
    (hs : IsSignFunction (Manifold.Orientation.euclidean 3) s) (h1 : s ∅ = 1) (L) :
    ((s L : ℤ) : ZMod 3) = L.bracket 1 := by
  obtain ⟨φ, hφ⟩ := (isSignFunction_iff_exists_linearMap hs.eq_mul_of_union).1 hs
  obtain ⟨T, hT⟩ := FramedLink.exists_linearMap_characterValue
    (Manifold.Orientation.euclidean 3) 0 1
  have hT1 (L) : T (SkeinModule.mk _ _ (-1) L) = 1 := by
    obtain ⟨n, c, γ, hc, hγ⟩ := FramedLink.exists_hasCores_forall_representsLoop L 0
    rw [hT, hc.characterValue_eq hγ]
    simp
  have hF (L) : T (φ (SkeinModule.mk _ _ 1 L)) = ((s L : ℤ) : ZMod 3) := by
    rw [hφ, map_smul, hT1, smul_eq_mul, mul_one]
  rw [← hF, SkeinModule.mk_eq_bracket_smul, map_smul, map_smul, hF, h1, smul_eq_mul]
  simp

/-- **The Barrett sign of `ℝ³`**: there is exactly one, and its value on a framed link is `(-1) ^ σ`
for the total self-linking number `σ` of the link. -/
theorem isBarrettSign_euclidean_iff
    {s : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) → ℤˣ} :
    IsBarrettSign (Manifold.Orientation.euclidean 3) s ↔ ∀ L, s L = L.linkingSign := by
  have key (s : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) → ℤˣ)
      (hs : IsBarrettSign (Manifold.Orientation.euclidean 3) s) (L) : s L = L.linkingSign := by
    have h : IsSignFunction (Manifold.Orientation.euclidean 3) FramedLink.linkingSign :=
      ⟨fun _ _ h => h.linkingSign_eq, fun _ _ _ h => h.linkingSign_eq,
        fun _ _ h => h.linkingSign_eq, fun _ _ _ => Published2.Links.SkeinSign.linkingSign_union⟩
    exact FramedLink.units_eq_of_cast_zmod_three_eq ((cast_eq_bracket hs.isSignFunction
      (empty hs) L).trans (cast_eq_bracket h FramedLink.linkingSign_empty L).symm)
  refine ⟨key s, fun h => ?_⟩
  obtain ⟨t, ht⟩ := exists_isBarrettSign (Manifold.Orientation.euclidean 3) (by simp)
  rwa [show s = t from funext fun L => (h L).trans (key t ht L).symm]

end Euclidean

end Published2.SkeinSign.Sanity
