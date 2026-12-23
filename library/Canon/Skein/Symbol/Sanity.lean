/-
Tests for the symbol of a skein.
-/
import Canon.Skein.Symbol
import Canon.Skein.WeightFiltration.Sanity
import Canon.Lemmas.Skein.WeightFiltration
import Canon.Lemmas.Skein.AlgebraAugmentation

/-!
# Tests for the symbol of a skein

The tests read `Skein.symbol` against its source.

* The pieces: the class map from `𝓕_i` onto `G_i` is onto, and the class of a skein is zero
  exactly when the skein lies in `𝓕_{i-1}`.
* Properties: the symbol of a skein which lies in the term `𝓕_i` and not in `𝓕_{i-1}` is its
  class in the piece `G_i`, in the degree `i`; the symbol vanishes exactly on the skeins which
  have no such index, among them the zero skein; a skein has at most one such index; lower terms
  do not change the symbol; units of the ring of coefficients come out of it; the symbol of a
  combination of simple diagrams of one weight and of lower terms is the combination of the
  classes `[f_S]` of these diagrams.
* The source's definition: if the classes of the simple diagrams are a basis, the symbol of a
  skein is the sum of the classes of the simple diagrams of greatest weight in its expansion,
  each with its coefficient, and the symbol vanishes at the zero skein only.
* The once-punctured torus with its ideal triangulation: the class of the curve `Circle × {-1}`
  has weight `2` and a symbol other than zero in the degree `2`; the unit has its symbol in the
  degree `0`; the symbol is not additive.  These tests hold for every orientation of the
  once-punctured torus, and one of them is read for the orientation of the torus, restricted.
* The torus with its meridian alone: the class of the longitude has its symbol in the degree
  `1`, and neither the unit nor the class of the meridian, of weight `0`, changes it.
-/

namespace Skein

namespace SymbolSanity

open scoped Manifold ContDiff

open Set Surface

/-! ### Properties -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The pieces are the quotients `𝓕_i / 𝓕_{i-1}`**, first half: the class in `G_i` of a skein
`β` of the term `𝓕_i` is zero exactly when `β` lies in the term `𝓕_{i-1}`. -/
theorem weightGradedPiece_mk_eq_zero_iff (𝒞 : Finset (Set F)) {β : SkeinAlgebra o R A} {i : ℤ}
    (hi : β ∈ weightFiltration o R A 𝒞 i) :
    weightGradedPiece.mk o R A 𝒞 i ⟨β, hi⟩ = 0 ↔ β ∈ weightFiltration o R A 𝒞 (i - 1) :=
  Submodule.Quotient.mk_eq_zero _

/-- **The pieces are the quotients `𝓕_i / 𝓕_{i-1}`**, second half: every element of `G_i` is
the class of a skein of the term `𝓕_i`. -/
theorem weightGradedPiece_mk_surjective (𝒞 : Finset (Set F)) (i : ℤ) :
    Function.Surjective (weightGradedPiece.mk o R A 𝒞 i) :=
  Submodule.mkQ_surjective _

/-- **The symbol of a skein of weight `i`.**  If a skein `β` lies in the term `𝓕_i` and not in
`𝓕_{i-1}`, then its symbol is its class in `G_i = 𝓕_i / 𝓕_{i-1}`, in the degree `i`. -/
theorem symbol_of_mem_of_notMem (𝒞 : Finset (Set F)) {β : SkeinAlgebra o R A} {i : ℤ}
    (hi : β ∈ weightFiltration o R A 𝒞 i) (hn : β ∉ weightFiltration o R A 𝒞 (i - 1)) :
    symbol o R A 𝒞 β =
      DirectSum.of (weightGradedPiece o R A 𝒞) i (weightGradedPiece.mk o R A 𝒞 i ⟨β, hi⟩) := by
  have hw := sInf_setOf_mem_weightFiltration o R A 𝒞 hi hn
  have key : ∀ (w : ℤ) (h : β ∈ weightFiltration o R A 𝒞 w), w = i →
      DirectSum.of (weightGradedPiece o R A 𝒞) w (weightGradedPiece.mk o R A 𝒞 w ⟨β, h⟩) =
        DirectSum.of (weightGradedPiece o R A 𝒞) i
          (weightGradedPiece.mk o R A 𝒞 i ⟨β, hi⟩) := by
    rintro w h rfl
    rfl
  have hmem : β ∈ weightFiltration o R A 𝒞 (sInf {j : ℤ | β ∈ weightFiltration o R A 𝒞 j}) :=
    hw.symm ▸ hi
  unfold symbol
  rw [dif_pos hmem]
  exact key _ hmem hw

/-- The symbol of the zero skein is zero. -/
theorem symbol_zero (𝒞 : Finset (Set F)) : symbol o R A 𝒞 0 = 0 := by
  unfold symbol
  split_ifs with h
  · rw [(weightGradedPiece_mk_eq_zero_iff o R A 𝒞 h).2 (Submodule.zero_mem _), map_zero]
  · rfl

/-- **Where the symbol vanishes.**  The symbol of a skein `β` is not zero exactly when `β` lies
in a term `𝓕_i` and not in `𝓕_{i-1}`, for some integer `i`. -/
theorem symbol_ne_zero_iff (𝒞 : Finset (Set F)) (β : SkeinAlgebra o R A) :
    symbol o R A 𝒞 β ≠ 0 ↔
      ∃ i : ℤ, β ∈ weightFiltration o R A 𝒞 i ∧ β ∉ weightFiltration o R A 𝒞 (i - 1) := by
  constructor
  · intro hne
    unfold symbol at hne
    split_ifs at hne with h
    · refine ⟨_, h, fun hn => hne ?_⟩
      rw [(weightGradedPiece_mk_eq_zero_iff o R A 𝒞 h).2 hn, map_zero]
    · exact absurd rfl hne
  · rintro ⟨i, hi, hn⟩
    rw [symbol_of_mem_of_notMem o R A 𝒞 hi hn]
    intro h0
    have h1 : weightGradedPiece.mk o R A 𝒞 i ⟨β, hi⟩ = 0 :=
      DirectSum.of_injective (β := weightGradedPiece o R A 𝒞) i (by rw [h0, map_zero])
    exact hn ((weightGradedPiece_mk_eq_zero_iff o R A 𝒞 hi).1 h1)

/-- **The weight of a skein is well defined.**  A skein lies in a term `𝓕_i` and not in
`𝓕_{i-1}` for at most one integer `i`. -/
theorem weight_unique (𝒞 : Finset (Set F)) {β : SkeinAlgebra o R A} {i j : ℤ}
    (hi : β ∈ weightFiltration o R A 𝒞 i) (hn : β ∉ weightFiltration o R A 𝒞 (i - 1))
    (hj : β ∈ weightFiltration o R A 𝒞 j) (hm : β ∉ weightFiltration o R A 𝒞 (j - 1)) :
    i = j := by
  rw [← sInf_setOf_mem_weightFiltration o R A 𝒞 hi hn,
    ← sInf_setOf_mem_weightFiltration o R A 𝒞 hj hm]

/-- The components of the symbol of a skein `β` which lies in `𝓕_i` and not in `𝓕_{i-1}`: the
class of `β` in the degree `i`, and zero in the other degrees. -/
theorem symbol_apply (𝒞 : Finset (Set F)) {β : SkeinAlgebra o R A} {i : ℤ}
    (hi : β ∈ weightFiltration o R A 𝒞 i) (hn : β ∉ weightFiltration o R A 𝒞 (i - 1)) :
    symbol o R A 𝒞 β i = weightGradedPiece.mk o R A 𝒞 i ⟨β, hi⟩ ∧
      ∀ j, j ≠ i → symbol o R A 𝒞 β j = 0 := by
  rw [symbol_of_mem_of_notMem o R A 𝒞 hi hn]
  exact ⟨DirectSum.of_eq_same i _, fun j hj => DirectSum.of_eq_of_ne i j _ hj⟩

/-- **Lower terms do not change the symbol.**  If `β` lies in `𝓕_i` and not in `𝓕_{i-1}`, and
`γ` lies in `𝓕_{i-1}`, then `β + γ` has the symbol of `β`: only the simple diagrams of greatest
weight contribute to the symbol. -/
theorem symbol_add_of_mem (𝒞 : Finset (Set F)) {β γ : SkeinAlgebra o R A} {i : ℤ}
    (hi : β ∈ weightFiltration o R A 𝒞 i) (hn : β ∉ weightFiltration o R A 𝒞 (i - 1))
    (hγ : γ ∈ weightFiltration o R A 𝒞 (i - 1)) :
    symbol o R A 𝒞 (β + γ) = symbol o R A 𝒞 β := by
  have hi' : β + γ ∈ weightFiltration o R A 𝒞 i :=
    Submodule.add_mem _ hi (weightFiltration_mono o R A 𝒞 (by omega) hγ)
  have hn' : β + γ ∉ weightFiltration o R A 𝒞 (i - 1) := fun h =>
    hn (by simpa using Submodule.sub_mem _ h hγ)
  rw [symbol_of_mem_of_notMem o R A 𝒞 hi' hn', symbol_of_mem_of_notMem o R A 𝒞 hi hn]
  congr 1
  have e : (⟨β + γ, hi'⟩ : weightFiltration o R A 𝒞 i) =
      ⟨β, hi⟩ + ⟨γ, weightFiltration_mono o R A 𝒞 (by omega) hγ⟩ := rfl
  rw [e, map_add, (weightGradedPiece_mk_eq_zero_iff o R A 𝒞 _).2 hγ, add_zero]

/-- **Units come out of the symbol.**  For a unit `c` of the ring of coefficients, the symbol
of `c • β` is `c` times the symbol of `β`. -/
theorem symbol_smul_of_isUnit (𝒞 : Finset (Set F)) {c : R} (hc : IsUnit c)
    (β : SkeinAlgebra o R A) : symbol o R A 𝒞 (c • β) = c • symbol o R A 𝒞 β := by
  obtain ⟨u, rfl⟩ := hc
  have hmem : ∀ j : ℤ, (u : R) • β ∈ weightFiltration o R A 𝒞 j ↔
      β ∈ weightFiltration o R A 𝒞 j := fun j =>
    ⟨fun h => by simpa [smul_smul] using Submodule.smul_mem _ ((u⁻¹ : Rˣ) : R) h,
      fun h => Submodule.smul_mem _ _ h⟩
  by_cases hex : ∃ i : ℤ, β ∈ weightFiltration o R A 𝒞 i ∧
      β ∉ weightFiltration o R A 𝒞 (i - 1)
  · obtain ⟨i, hi, hn⟩ := hex
    rw [symbol_of_mem_of_notMem o R A 𝒞 ((hmem i).2 hi) (fun h => hn ((hmem _).1 h)),
      symbol_of_mem_of_notMem o R A 𝒞 hi hn, ← DirectSum.of_smul, ← map_smul]
    rfl
  · have h0 : symbol o R A 𝒞 β = 0 := by
      by_contra h
      exact hex ((symbol_ne_zero_iff o R A 𝒞 β).1 h)
    have h1 : symbol o R A 𝒞 ((u : R) • β) = 0 := by
      by_contra h
      obtain ⟨i, hi, hn⟩ := (symbol_ne_zero_iff o R A 𝒞 _).1 h
      exact hex ⟨i, (hmem i).1 hi, fun h' => hn ((hmem _).2 h')⟩
    rw [h0, h1, smul_zero]

/-- **The formula of the source.**  Let `S_1, …, S_n` be simple diagrams of weight `w`, let
`a_1, …, a_n` be coefficients and `γ` a skein of `𝓕_{w-1}`, and let the combination
`∑ a_k S_k` not lie in `𝓕_{w-1}`.  Then the symbol of `∑ a_k S_k + γ` is `∑ a_k [f_{S_k}]`, in
the degree `w`, where `[f_S]` is the class of the simple diagram `S` in `G_w`. -/
theorem symbol_sum_curveClass (𝒞 : Finset (Set F)) {n : ℕ} (S : Fin n → Set F) (a : Fin n → R)
    {w : ℕ} (hS : ∀ k, IsMulticurve (S k)) (hw : ∀ k, diagramWeight 𝒞 (S k) = w)
    {γ : SkeinAlgebra o R A} (hγ : γ ∈ weightFiltration o R A 𝒞 ((w : ℤ) - 1))
    (hn : ∑ k, a k • curveClass o R A (S k) ∉ weightFiltration o R A 𝒞 ((w : ℤ) - 1)) :
    symbol o R A 𝒞 (∑ k, a k • curveClass o R A (S k) + γ) =
      DirectSum.of (weightGradedPiece o R A 𝒞) w
        (∑ k, a k • weightGradedPiece.mk o R A 𝒞 w
          ⟨curveClass o R A (S k),
            curveClass_mem_weightFiltration o R A (hS k) (hw k) le_rfl⟩) := by
  have hmem : ∀ k, curveClass o R A (S k) ∈ weightFiltration o R A 𝒞 (w : ℤ) := fun k =>
    curveClass_mem_weightFiltration o R A (hS k) (hw k) le_rfl
  have hi : ∑ k, a k • curveClass o R A (S k) ∈ weightFiltration o R A 𝒞 (w : ℤ) :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hmem k)
  rw [symbol_add_of_mem o R A 𝒞 hi hn hγ, symbol_of_mem_of_notMem o R A 𝒞 hi hn]
  congr 1
  have e : (⟨∑ k, a k • curveClass o R A (S k), hi⟩ : weightFiltration o R A 𝒞 (w : ℤ)) =
      ∑ k, a k • (⟨curveClass o R A (S k), hmem k⟩ : weightFiltration o R A 𝒞 (w : ℤ)) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    rfl
  rw [e, map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul _ _ _

/-! ### The source's definition -/

/-- **The source's definition**, under its theorem that the simple diagrams form a basis.  Let
`b` be a basis of the skein algebra made of the classes of simple diagrams `S j`, such that the
class of every simple diagram is one of the `b j`, with the same weight: one simple diagram for
each isotopy class.  Let `w` be the weight of the skein `β`, the greatest of the weights of the
simple diagrams with a non-zero coefficient in the expansion of `β`.  Then the symbol of `β` is
the sum of the classes `[f_{S j}]` of the simple diagrams of weight `w` of the expansion, each
with its coefficient, in the degree `w`. -/
theorem symbol_eq_sum_of_basis {ι : Type*} (𝒞 : Finset (Set F))
    (b : Module.Basis ι R (SkeinAlgebra o R A)) (S : ι → Set F) (hS : ∀ j, IsMulticurve (S j))
    (hb : ∀ j, b j = curveClass o R A (S j))
    (hw : ∀ S' : Set F, IsMulticurve S' → ∃ j, curveClass o R A S' = b j ∧
      diagramWeight 𝒞 S' = diagramWeight 𝒞 (S j))
    (β : SkeinAlgebra o R A) {w : ℕ}
    (hgr : IsGreatest ((fun j => diagramWeight 𝒞 (S j)) '' ((b.repr β).support : Set ι)) w) :
    symbol o R A 𝒞 β = DirectSum.of (weightGradedPiece o R A 𝒞) w
      (∑ j ∈ (b.repr β).support,
        if h : diagramWeight 𝒞 (S j) = w then
          b.repr β j • weightGradedPiece.mk o R A 𝒞 w
            ⟨curveClass o R A (S j), curveClass_mem_weightFiltration o R A (hS j) h le_rfl⟩
        else 0) := by
  obtain ⟨⟨j₀, hj₀, hwj₀⟩, hub⟩ := hgr
  have hwj₀' : diagramWeight 𝒞 (S j₀) = w := hwj₀
  have hle : ∀ j ∈ (b.repr β).support, ∃ w' : ℕ, diagramWeight 𝒞 (S j) = w' ∧
      (w' : ℤ) ≤ w := by
    intro j hj
    have h1 : diagramWeight 𝒞 (S j) ≤ (w : ℕ∞) := hub ⟨j, hj, rfl⟩
    obtain ⟨w', hw'⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top w) h1)
    refine ⟨w', hw'.symm, ?_⟩
    have h2 : (w' : ℕ∞) ≤ w := hw' ▸ h1
    exact_mod_cast h2
  have hi : β ∈ weightFiltration o R A 𝒞 (w : ℤ) :=
    (WeightFiltrationSanity.mem_weightFiltration_iff_forall_support o R A 𝒞 b S hS hb hw
      β w).2 hle
  have hn : β ∉ weightFiltration o R A 𝒞 ((w : ℤ) - 1) := by
    intro h
    obtain ⟨w', hw', hlt⟩ :=
      (WeightFiltrationSanity.mem_weightFiltration_iff_forall_support o R A 𝒞 b S hS hb hw
        β _).1 h j₀ hj₀
    rw [hwj₀'] at hw'
    have hww : w = w' := by exact_mod_cast hw'
    omega
  rw [symbol_of_mem_of_notMem o R A 𝒞 hi hn]
  congr 1
  have hterm : ∀ j ∈ (b.repr β).support,
      b.repr β j • b j ∈ weightFiltration o R A 𝒞 (w : ℤ) := by
    intro j hj
    obtain ⟨w', hw', hle'⟩ := hle j hj
    rw [hb j]
    exact Submodule.smul_mem _ _ (curveClass_mem_weightFiltration o R A (hS j) hw' hle')
  have e : (⟨β, hi⟩ : weightFiltration o R A 𝒞 (w : ℤ)) =
      ∑ j ∈ (b.repr β).support.attach, ⟨b.repr β j.1 • b j.1, hterm j.1 j.2⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    show β = ∑ j ∈ (b.repr β).support.attach, b.repr β j.1 • b j.1
    rw [Finset.sum_attach (b.repr β).support (fun j => b.repr β j • b j)]
    exact (b.linearCombination_repr β).symm
  rw [e, map_sum]
  conv_rhs => rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨w', hw', hle'⟩ := hle j.1 j.2
  split_ifs with h
  · have e' : (⟨b.repr β j.1 • b j.1, hterm j.1 j.2⟩ : weightFiltration o R A 𝒞 (w : ℤ)) =
        b.repr β j.1 • ⟨curveClass o R A (S j.1),
          curveClass_mem_weightFiltration o R A (hS j.1) h le_rfl⟩ := by
      apply Subtype.ext
      show b.repr β j.1 • b j.1 = b.repr β j.1 • curveClass o R A (S j.1)
      rw [hb]
    rw [e', map_smul]
  · refine (weightGradedPiece_mk_eq_zero_iff o R A 𝒞 _).2 ?_
    rw [hb]
    refine Submodule.smul_mem _ _ (curveClass_mem_weightFiltration o R A (hS j.1) hw' ?_)
    have hne : w' ≠ w := fun hww => h (by rw [hw', hww])
    omega

/-- **The symbol vanishes at zero only**, under the source's theorem that the simple diagrams
form a basis.  Let `b` be a basis of the skein algebra made of the classes of simple diagrams
`S j` of finite weight, such that the class of every simple diagram is one of the `b j`, with
the same weight.  Then the symbol of a skein `β` is zero exactly when `β = 0`: a skein which is
not zero has a weight `w ≥ 0`, it lies in `𝓕_w` and not in `𝓕_{w-1}`, and its class in `G_w` is
not zero. -/
theorem symbol_eq_zero_iff_of_basis {ι : Type*} (𝒞 : Finset (Set F))
    (b : Module.Basis ι R (SkeinAlgebra o R A)) (S : ι → Set F) (hS : ∀ j, IsMulticurve (S j))
    (hb : ∀ j, b j = curveClass o R A (S j))
    (hw : ∀ S' : Set F, IsMulticurve S' → ∃ j, curveClass o R A S' = b j ∧
      diagramWeight 𝒞 S' = diagramWeight 𝒞 (S j))
    (hfin : ∀ j, diagramWeight 𝒞 (S j) ≠ ⊤) (β : SkeinAlgebra o R A) :
    symbol o R A 𝒞 β = 0 ↔ β = 0 := by
  refine ⟨fun h0 => ?_, fun h => h ▸ symbol_zero o R A 𝒞⟩
  by_contra hβ
  have hne : (b.repr β).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => hβ (b.repr.map_eq_zero_iff.1 h0)
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (b.repr β).support
    (fun j => diagramWeight 𝒞 (S j)) hne
  obtain ⟨w, hw₀⟩ := ENat.ne_top_iff_exists.1 (hfin j₀)
  refine (symbol_ne_zero_iff o R A 𝒞 β).2 ⟨w, ?_, ?_⟩ h0
  · refine (WeightFiltrationSanity.mem_weightFiltration_iff_forall_support o R A 𝒞 b S hS hb hw
      β w).2 fun j hj => ?_
    obtain ⟨w', hw'⟩ := ENat.ne_top_iff_exists.1 (hfin j)
    refine ⟨w', hw'.symm, ?_⟩
    have h : (w' : ℕ∞) ≤ w := by
      rw [hw', hw₀]
      exact hmax j hj
    exact_mod_cast h
  · intro h
    obtain ⟨w', hw', hlt⟩ :=
      (WeightFiltrationSanity.mem_weightFiltration_iff_forall_support o R A 𝒞 b S hS hb hw
        β _).1 h j₀ hj₀
    rw [← hw₀] at hw'
    have hww : w = w' := by exact_mod_cast hw'
    omega

end General

/-! ### The once-punctured torus with its ideal triangulation -/

section PuncturedTorus

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

open Classical in
/-- **The source's setting.**  For the ideal triangulation
`Surface.IdealTriangulation.puncturedTorus` of the once-punctured torus, whose edges are the
arcs of the meridian, of the longitude and of the diagonal, the simple diagram `Circle × {-1}`
has weight `0 + 1 + 1 = 2`.  When `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients, its
class does not lie in `𝓕_1`, and the symbol of the class is its class `[f_S]` in
`G_2 = 𝓕_2 / 𝓕_1`, in the degree `2`. -/
theorem symbol_curveClass_puncturedTorus_neg_meridian
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    symbol o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)
        (curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1}) =
      DirectSum.of
        (weightGradedPiece o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)) 2
        (weightGradedPiece.mk o R A
          (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2
          ⟨curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1},
            curveClass_neg_meridian_mem_weightFiltration_two o R A⟩) :=
  symbol_of_mem_of_notMem o R A _ (curveClass_neg_meridian_mem_weightFiltration_two o R A)
    (curveClass_neg_meridian_notMem_weightFiltration_one o R A hA h2)

open Classical in
/-- The symbol of the class of the curve `Circle × {-1}` of the once-punctured torus is not
zero, when `A + A⁻¹ = 1` and `2 ≠ 0`. -/
theorem symbol_curveClass_puncturedTorus_neg_meridian_ne_zero
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    symbol o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)
      (curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1}) ≠ 0 :=
  (symbol_ne_zero_iff o R A _ _).2 ⟨2, curveClass_neg_meridian_mem_weightFiltration_two o R A,
    curveClass_neg_meridian_notMem_weightFiltration_one o R A hA h2⟩

open Classical in
/-- Over the complex numbers at the primitive sixth root of unity `1/2 + (√3/2) i`, the symbol
of the class of the curve `Circle × {-1}` of the once-punctured torus is not zero. -/
theorem symbol_curveClass_puncturedTorus_neg_meridian_complex_ne_zero :
    symbol o ℂ SixthRoot.unit (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)
      (curveClass o ℂ SixthRoot.unit {x : puncturedTorus | (x : Circle × Circle).2 = -1}) ≠ 0 :=
  symbol_curveClass_puncturedTorus_neg_meridian_ne_zero o ℂ SixthRoot.unit
    SixthRoot.unit_add_inv two_ne_zero

open Classical in
/-- **The symbol of the unit.**  When `A + A⁻¹ = 1` over a ring which is not zero, the unit of
the skein algebra of the once-punctured torus, the class of the empty diagram, has weight `0`:
its symbol is its class in `G_0 = 𝓕_0 / 𝓕_{-1} = 𝓕_0`, in the degree `0`, and it is not zero. -/
theorem symbol_one_puncturedTorus [Nontrivial R] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    symbol o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1 =
        DirectSum.of
          (weightGradedPiece o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet))
          0 (weightGradedPiece.mk o R A
            (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 0
            ⟨1, one_mem_weightFiltration o R A _ le_rfl⟩) ∧
      symbol o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1 ≠ 0 := by
  have hn : (1 : SkeinAlgebra o R A) ∉ weightFiltration o R A
      (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) (0 - 1) :=
    one_notMem_weightFiltration_of_neg o R A hA _ (by norm_num)
  exact ⟨symbol_of_mem_of_notMem o R A _ (one_mem_weightFiltration o R A _ le_rfl) hn,
    (symbol_ne_zero_iff o R A _ _).2 ⟨0, one_mem_weightFiltration o R A _ le_rfl, hn⟩⟩

open Classical in
/-- **Only the greatest weight counts.**  On the once-punctured torus, when `A + A⁻¹ = 1` and
`2 ≠ 0`, adding a multiple of the unit, of weight `0`, to the class of the curve `Circle × {-1}`,
of weight `2`, does not change the symbol. -/
theorem symbol_curveClass_puncturedTorus_neg_meridian_add_smul_one
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) (c : R) :
    symbol o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)
        (curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} +
          c • (1 : SkeinAlgebra o R A)) =
      symbol o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)
        (curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1}) :=
  symbol_add_of_mem o R A _ (curveClass_neg_meridian_mem_weightFiltration_two o R A)
    (curveClass_neg_meridian_notMem_weightFiltration_one o R A hA h2)
    (Submodule.smul_mem _ _ (one_mem_weightFiltration o R A _ (by norm_num)))

open Classical in
/-- **The symbol separates the weights.**  On the once-punctured torus, when `A + A⁻¹ = 1` and
`2 ≠ 0`, the symbols of the class of the curve `Circle × {-1}` and of the unit differ: the first
lies in the degree `2` and the second in the degree `0`. -/
theorem symbol_curveClass_puncturedTorus_neg_meridian_ne_symbol_one
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    symbol o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)
        (curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1}) ≠
      symbol o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1 := by
  have : Nontrivial R := nontrivial_of_ne _ _ h2
  intro h
  have h0 := DFunLike.congr_fun h (0 : ℤ)
  rw [(symbol_apply o R A _ (curveClass_neg_meridian_mem_weightFiltration_two o R A)
      (curveClass_neg_meridian_notMem_weightFiltration_one o R A hA h2)).2 0 (by norm_num),
    (symbol_one_puncturedTorus o R A hA).1, DirectSum.of_eq_same] at h0
  exact one_notMem_weightFiltration_of_neg o R A hA _ (by norm_num)
    ((weightGradedPiece_mk_eq_zero_iff o R A _ _).1 h0.symm)

open Classical in
/-- **The symbol is not additive.**  On the once-punctured torus, when `A + A⁻¹ = 1` and
`2 ≠ 0`, the symbol of the sum of the class of the curve `Circle × {-1}` and of the unit is the
symbol of the class of the curve, and not the sum of the two symbols. -/
theorem symbol_add_ne_add
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    symbol o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)
        (curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} + 1) ≠
      symbol o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)
          (curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1}) +
        symbol o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1 := by
  have : Nontrivial R := nontrivial_of_ne _ _ h2
  have h := symbol_curveClass_puncturedTorus_neg_meridian_add_smul_one o R A hA h2 1
  rw [one_smul] at h
  rw [h]
  intro h'
  refine (symbol_one_puncturedTorus o R A hA).2 ?_
  calc symbol o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1
      = symbol o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)
            (curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1}) +
          symbol o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1 -
        symbol o R A (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)
          (curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1}) := by abel
    _ = 0 := by rw [← h', sub_self]

open Classical in
/-- **A fixed orientation.**  The once-punctured torus carries the orientation of the torus
`Circle × Circle`, restricted to it.  For this orientation, over the complex numbers at the
primitive sixth root of unity `1/2 + (√3/2) i`, the symbol of the class of the curve
`Circle × {-1}` is its class in `G_2`, in the degree `2`, and it is not zero. -/
theorem symbol_curveClass_puncturedTorus_neg_meridian_restrictOpens :
    symbol (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ SixthRoot.unit
          (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)
          (curveClass (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ SixthRoot.unit
            {x : puncturedTorus | (x : Circle × Circle).2 = -1}) =
        DirectSum.of
          (weightGradedPiece (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ
            SixthRoot.unit (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)) 2
          (weightGradedPiece.mk (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ
            SixthRoot.unit (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2
            ⟨curveClass (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ SixthRoot.unit
              {x : puncturedTorus | (x : Circle × Circle).2 = -1},
              curveClass_neg_meridian_mem_weightFiltration_two _ ℂ SixthRoot.unit⟩) ∧
      symbol (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ SixthRoot.unit
          (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet)
          (curveClass (Surface.torusOrientation.restrictOpens puncturedTorus) ℂ SixthRoot.unit
            {x : puncturedTorus | (x : Circle × Circle).2 = -1}) ≠ 0 :=
  ⟨symbol_curveClass_puncturedTorus_neg_meridian _ ℂ SixthRoot.unit SixthRoot.unit_add_inv
      two_ne_zero,
    symbol_curveClass_puncturedTorus_neg_meridian_complex_ne_zero _⟩

end PuncturedTorus

/-! ### The torus with its meridian -/

section Torus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **A skein of weight one.**  On the torus, for the meridian `Circle × {1}` alone, the class
of the longitude `{1} × Circle` has weight `1`, when `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of
coefficients: its symbol is its class in `G_1 = 𝓕_1 / 𝓕_0`, in the degree `1`. -/
theorem symbol_curveClass_torus_longitude
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    symbol Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1}) =
      DirectSum.of
        (weightGradedPiece Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}) 1
        (weightGradedPiece.mk Surface.torusOrientation R A
          {{x : Circle × Circle | x.2 = 1}} 1
          ⟨curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1},
            curveClass_torus_longitude_mem_weightFiltration_one R A⟩) :=
  symbol_of_mem_of_notMem _ R A _ (curveClass_torus_longitude_mem_weightFiltration_one R A)
    (curveClass_torus_longitude_notMem_weightFiltration_zero R A hA h2)

/-- **A lower term of the next weight.**  On the torus, for the meridian alone, when
`A + A⁻¹ = 1` and `2 ≠ 0`, adding the unit, of weight `0`, to the class of the longitude, of
weight `1`, does not change the symbol: the symbol forgets the term `𝓕_0` just below. -/
theorem symbol_curveClass_torus_longitude_add_one
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    symbol Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} + 1) =
      symbol Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1}) :=
  symbol_add_of_mem _ R A _ (curveClass_torus_longitude_mem_weightFiltration_one R A)
    (curveClass_torus_longitude_notMem_weightFiltration_zero R A hA h2)
    (one_mem_weightFiltration _ R A _ (by norm_num))

/-- On the torus, for the meridian alone, when `A + A⁻¹ = 1` and `2 ≠ 0`, adding the class of
the meridian, a simple diagram of weight `0`, to the class of the longitude does not change the
symbol. -/
theorem symbol_curveClass_torus_longitude_add_meridian
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    symbol Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} +
          curveClass Surface.torusOrientation R A {x : Circle × Circle | x.2 = 1}) =
      symbol Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1}) :=
  symbol_add_of_mem _ R A _ (curveClass_torus_longitude_mem_weightFiltration_one R A)
    (curveClass_torus_longitude_notMem_weightFiltration_zero R A hA h2)
    (WeightFiltrationSanity.curveClass_torus_meridian_mem_zero R A)

end Torus

end SymbolSanity

end Skein
