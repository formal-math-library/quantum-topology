import Canon.RepresentationTheory.Springer.SpringerRepresentation
import Canon.Lemmas.ComplementaryLemmas.Springer.Fibre

noncomputable section

open LaurentPolynomial

/-- `v³ · q(v⁻²) = v`: the conversion `P ↦ v^d P(v⁻²)` on `P = q`, `d = 3`. -/
theorem Polynomial.toSoergelNormalization_X_three :
    (Polynomial.X : Polynomial ℤ).toSoergelNormalization 3 = T 1 := by
  rw [Polynomial.toSoergelNormalization, Polynomial.aeval_X, ← T_add]
  norm_num

namespace CoxeterSystem.SpringerRepresentationSanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem length_le_of_bruhatLE {u w : W} (h : cs.BruhatLE u w) : cs.length u ≤ cs.length w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => obtain ⟨_, _, _, hlt⟩ := hbc; exact ih.trans hlt.le

theorem length_lt_of_bruhatLE {u w : W} (h : cs.BruhatLE u w) (hne : u ≠ w) :
    cs.length u < cs.length w := by
  induction h with
  | refl => exact absurd rfl hne
  | tail hab hbc _ =>
    obtain ⟨_, _, _, hlt⟩ := hbc; exact (length_le_of_bruhatLE cs hab).trans_lt hlt

theorem simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h ↦ by
  simpa [h] using cs.length_simple i

theorem bruhatLE_one_simple (i : B) : cs.BruhatLE 1 (cs.simple i) :=
  Relation.ReflTransGen.single ⟨cs.simple i, cs.isReflection_simple i, (one_mul _).symm, by simp⟩

theorem interval_one_simple (i : B) :
    {y | cs.BruhatLE 1 y ∧ 1 ≠ y ∧ cs.BruhatLE y (cs.simple i)} = {cs.simple i} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hy, hys⟩
    by_contra hne
    have := length_lt_of_bruhatLE cs hys hne
    rw [length_simple, Nat.lt_one_iff, length_eq_zero_iff] at this
    exact hy this.symm
  · rintro rfl
    exact ⟨bruhatLE_one_simple cs i, (simple_ne_one cs i).symm, Relation.ReflTransGen.refl⟩

theorem coeff_T (m n : ℤ) : (T m : ℤ[T;T⁻¹]).coeff n = if m = n then 1 else 0 := by
  rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

variable (c : ℤ)

/-- `T̄_s = T_s⁻¹ = T_s − (v_s − v_s⁻¹)` in the regular module: `T̄_s δ_1 = δ_s − (v_s − v_s⁻¹) δ_1`
(Lusztig §4). -/
theorem heckeBarStandard_simple (i : B) :
    cs.heckeBarStandard (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) =
      Finsupp.single (cs.simple i) (1 : ℤ[T;T⁻¹]) -
        (T c - T (-c) : ℤ[T;T⁻¹]) • Finsupp.single 1 (1 : ℤ[T;T⁻¹]) := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (cs.simple i))
  unfold heckeBarStandard
  generalize Classical.choose (cs.exists_isReduced (cs.simple i)) = ω at hred hprod ⊢
  have hlen : ω.length = 1 := by rw [IsReduced, ← hprod, length_simple] at hred; exact hred.symm
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
  rw [wordProd_singleton] at hprod
  simp [hprod, iwahoriHeckeOperator, cs.not_isLeftDescent_one]

/-- `r_{1,s} = v_s⁻¹ − v_s`: `T̄_s = T_s⁻¹ = T_s − (v_s − v_s⁻¹)` (Lusztig §4.3). -/
theorem heckeBarCoeff_one_simple (i : B) :
    cs.heckeBarCoeff (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) = T (-c) - T c := by
  rw [heckeBarCoeff, heckeBarStandard_simple]
  simp [simple_ne_one]

variable (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j)

/-- `p_{w,w} = 1`. -/
theorem klPolynomial_self (w : W) : cs.klPolynomial L hL w w = 1 := by
  simp [klPolynomial, klPolynomialAux]

/-- `p_{1,s}` is minus the negative-degree part of `r̄_{1,s} = v_s − v_s⁻¹`, for a constant weight
`c` of any sign (the step `x = 1`, `w = s` of the recursion of Lusztig's Theorem 5.2). -/
theorem klPolynomial_one_simple_eq (i : B) :
    cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) =
      -AddMonoidAlgebra.ofCoeff (Finsupp.filter (· < 0) (T c - T (-c) : ℤ[T;T⁻¹]).coeff) := by
  rw [klPolynomial, length_simple, length_one, Nat.sub_zero, klPolynomialAux,
    if_neg (simple_ne_one cs i).symm, interval_one_simple, finsum_mem_singleton,
    heckeBarCoeff_one_simple]
  simp [klPolynomialAux]

/-- `p_{1,s} = v_s⁻¹` for a positive constant weight: `c_s = T_s + v_s⁻¹` (Lusztig §5). -/
theorem klPolynomial_one_simple (hc : 0 < c) (i : B) :
    cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) = T (-c) := by
  rw [klPolynomial_one_simple_eq]
  ext n
  simp only [AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg,
    Pi.neg_apply, Finsupp.filter_apply, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
    coeff_T]
  split_ifs <;> omega

/-- The classical `P_{w,w} = 1`. -/
theorem klPolynomialClassical_self (w : W) : cs.klPolynomialClassical w w = 1 := by
  simp [klPolynomialClassical, klPolynomial_self]

/-- The classical `P_{1,s} = 1` (`p_{1,s} = v⁻¹ P_{1,s}(v²)`). -/
theorem klPolynomialClassical_one_simple (i : B) :
    cs.klPolynomialClassical 1 (cs.simple i) = 1 := by
  rw [klPolynomialClassical, klPolynomial_one_simple cs 1 one_pos, length_simple, length_one]
  simp [Finset.sum_range_succ]

/-- `h_{w,w} = 1`. -/
theorem klPolynomialSoergel_self (w : W) : cs.klPolynomialSoergel w w = 1 := by
  rw [klPolynomialSoergel, klPolynomialClassical_self, Nat.sub_self,
    Polynomial.toSoergelNormalization, map_one, mul_one, Nat.cast_zero, T_zero]

/-- `h_{1,s} = v` (Elias–Williamson, Theorem 2.3: `H̲_s = H_s + v`). -/
theorem klPolynomialSoergel_one_simple (i : B) : cs.klPolynomialSoergel 1 (cs.simple i) = T 1 := by
  rw [klPolynomialSoergel, klPolynomialClassical_one_simple, length_simple, length_one,
    Polynomial.toSoergelNormalization, map_one, mul_one]
  rfl

/-- Soergel's `h_{1,s}` is the bar `p̄_{1,s}` of Lusztig's `p_{1,s}` at `L = ℓ`. -/
theorem klPolynomialSoergel_one_simple_eq_invert (i : B) :
    cs.klPolynomialSoergel 1 (cs.simple i) =
      invert (cs.klPolynomial (fun _ ↦ 1) (fun _ _ _ ↦ rfl) 1 (cs.simple i)) := by
  rw [klPolynomialSoergel_one_simple, klPolynomial_one_simple cs 1 one_pos, invert_T, neg_neg]

end CoxeterSystem.SpringerRepresentationSanity

namespace CoxeterMatrix.Realization.SpringerRepresentationSanity

open Module TensorProduct

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- The box labelled `f` sends `1` to `f`. -/
theorem polynomialBox_apply_one (n : ℕ)
    (f : ↥(LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n)) :
    (show 𝓡 from P.polynomialBox cs n f (show P.StandardBimodule cs 1 from (1 : 𝓡))) = f :=
  mul_one _

/-- Boxes multiply: the box `fg` is the box `g` followed by the box `f`. -/
theorem polynomialBox_mul (n m : ℕ)
    (f : ↥(LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n))
    (g : ↥(LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ m)) :
    P.polynomialBox cs (n + m) ⟨f * g, by rw [pow_add]; exact Submodule.mul_mem_mul f.2 g.2⟩ =
      P.polynomialBox cs n f ∘ₗ P.polynomialBox cs m g :=
  LinearMap.ext fun x ↦ mul_assoc (f : 𝓡) (g : 𝓡) (show 𝓡 from x)

/-- The box labelled `0` is the zero morphism. -/
theorem polynomialBox_zero (n : ℕ) : P.polynomialBox cs n 0 = 0 :=
  LinearMap.ext fun x ↦ zero_mul (show 𝓡 from x)

end CoxeterMatrix.Realization.SpringerRepresentationSanity

namespace SpringerRepresentationSanity

open Matrix Topology FlagVariety ComplementaryLemmas.Springer

universe u

section General

variable {R : Type u} [CommRing R] {G 𝔤 : Type u} [Group G] [TopologicalSpace G]
  [TopologicalSpace 𝔤] [MulAction G 𝔤] {B T : Subgroup G} {𝔟 𝔱 𝒩 : Set 𝔤}

/-- On `H_0` of a fibre that is not empty no element of `W` acts by `-1`. -/
theorem SpringerRepresentation.rep_zero_ne_neg_one (S : SpringerRepresentation R B T 𝔟 𝔱 𝒩)
    {x : 𝔤} (y : FlagVariety B) (hy : (y, x) ∈ springerResolution B 𝔟 𝒩) (h2 : (2 : R) ≠ 0)
    (w : Subgroup.normalizer (T : Set G) ⧸ T.subgroupOf (Subgroup.normalizer (T : Set G))) :
    S.rep x 0 w ≠ -1 := fun h => by
  let e := AlgebraicTopology.singularHomologyZeroLinearEquiv (ModuleCat.of R R)
    ↥{y : FlagVariety B | (y, x) ∈ springerResolution B 𝔟 𝒩}
  have h1 : e.symm (Finsupp.single (ZerothHomotopy.mk ⟨y, hy⟩) (1 : R)) =
      -e.symm (Finsupp.single (ZerothHomotopy.mk ⟨y, hy⟩) (1 : R)) :=
    LinearMap.congr_fun ((S.rep_zero x w).symm.trans h) _
  rw [← map_neg, e.symm.injective.eq_iff] at h1
  have h3 := DFunLike.congr_fun h1 (ZerothHomotopy.mk ⟨y, hy⟩)
  rw [Finsupp.neg_apply, Finsupp.single_eq_same] at h3
  exact h2 (by linear_combination h3)

/-- Over `x ∉ 𝒩` the fibre is empty and `W` acts trivially. -/
theorem SpringerRepresentation.rep_eq_one_of_not_mem (S : SpringerRepresentation R B T 𝔟 𝔱 𝒩)
    {x : 𝔤} (hx : x ∉ 𝒩) (i : ℕ)
    (w : Subgroup.normalizer (T : Set G) ⧸ T.subgroupOf (Subgroup.normalizer (T : Set G))) :
    S.rep x i w = 1 := by
  by_cases hi : i = 0
  · subst hi
    exact S.rep_zero x w
  · have : IsEmpty ↥{y : FlagVariety B | (y, x) ∈ springerResolution B 𝔟 𝒩} := ⟨fun y => hx y.2.2⟩
    have := AlgebraicTopology.subsingleton_singularHomology_of_totallyDisconnectedSpace
      (ModuleCat.of R R) hi ↥{y : FlagVariety B | (y, x) ∈ springerResolution B 𝔟 𝒩}
    exact LinearMap.ext fun _ => this.elim _ _

/-- If `w` acts trivially on `H_i(Bₓ)` and the translation to `B_{g•x}` is surjective on homology,
then `w` acts trivially on `H_i(B_{g•x})`. -/
theorem SpringerRepresentation.rep_smul_eq_one (S : SpringerRepresentation R B T 𝔟 𝔱 𝒩) (g : G)
    {x : 𝔤} {i : ℕ} (φ : C(↥{y : FlagVariety B | (y, x) ∈ springerResolution B 𝔟 𝒩},
      ↥{y : FlagVariety B | (y, g • x) ∈ springerResolution B 𝔟 𝒩}))
    (hφ : ∀ y, (φ y : FlagVariety B) = g • (y : FlagVariety B))
    (hsurj : Function.Surjective ((TopCat.singularHomology R i).map (TopCat.ofHom φ)))
    (w : Subgroup.normalizer (T : Set G) ⧸ T.subgroupOf (Subgroup.normalizer (T : Set G)))
    (hw : S.rep x i w = 1) : S.rep (g • x) i w = 1 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := hsurj v
  rw [← S.rep_equivariant g x i φ hφ w u, hw]
  rfl

/-- The Springer representation is determined by the deck transformations: two of them agree on a
class `c` of `H_i(Bₓ)` as soon as, for some `V` with `H_i(Bₓ) → H_i(𝔤̃_V)` injective, the image of
`c` is the class of a cycle in `𝔤̃^rs` arbitrarily near `x`. -/
theorem rep_apply_eq (S S' : SpringerRepresentation R B T 𝔟 𝔱 𝒩) {x : 𝔤} (hx : x ∈ 𝒩) {V : Set 𝔤}
    (hV : IsOpen V) (hxV : x ∈ V) (n : Subgroup.normalizer (T : Set G)) (i : ℕ)
    (k : C(↥{y : FlagVariety B | (y, x) ∈ springerResolution B 𝔟 𝒩}, ↥(springerResolution B 𝔟 V)))
    (hk : ∀ y, (k y : FlagVariety B × 𝔤) = ((y : FlagVariety B), x))
    (hinj : Function.Injective ((TopCat.singularHomology R i).map (TopCat.ofHom k))) (c)
    (hc : ∀ U ⊆ V, IsOpen U → x ∈ U →
      ∃ p q : C(↥(springerResolution T 𝔱 U), ↥(springerResolution B 𝔟 V)),
        (∀ (g : G) (y : 𝔤) (h : ((g : FlagVariety T), y) ∈ springerResolution T 𝔱 U),
          (p ⟨_, h⟩ : FlagVariety B × 𝔤) = ((g : FlagVariety B), y)) ∧
        (∀ (g : G) (y : 𝔤) (h : ((g : FlagVariety T), y) ∈ springerResolution T 𝔱 U),
          (q ⟨_, h⟩ : FlagVariety B × 𝔤) = (((g * (n : G)⁻¹ : G) : FlagVariety B), y)) ∧
        ∃ z, (TopCat.singularHomology R i).map (TopCat.ofHom p) z =
          (TopCat.singularHomology R i).map (TopCat.ofHom k) c) :
    S.rep x i n c = S'.rep x i n c := by
  obtain ⟨U, hUV, hU, hxU, h⟩ := S.rep_deck x hx V hV hxV
  obtain ⟨U', hUV', hU', hxU', h'⟩ := S'.rep_deck x hx V hV hxV
  obtain ⟨p, q, hp, hq, -⟩ := hc U hUV hU hxU
  obtain ⟨p', q', hp', hq', -⟩ := hc U' hUV' hU' hxU'
  obtain ⟨p₀, q₀, hp₀, hq₀, z, hz⟩ := hc (U ∩ U') (Set.inter_subset_left.trans hUV)
    (hU.inter hU') ⟨hxU, hxU'⟩
  let ι : C(↥(springerResolution T 𝔱 (U ∩ U')), ↥(springerResolution T 𝔱 U)) :=
    ⟨fun y => ⟨y.1, y.2.1, y.2.2.1⟩, by fun_prop⟩
  let ι' : C(↥(springerResolution T 𝔱 (U ∩ U')), ↥(springerResolution T 𝔱 U')) :=
    ⟨fun y => ⟨y.1, y.2.1, y.2.2.2⟩, by fun_prop⟩
  have e : p.comp ι = p₀ := by
    ext ⟨⟨g, y⟩, hy⟩ : 2
    induction g using Quotient.inductionOn with
    | _ g => exact (hp g y _).trans (hp₀ g y hy).symm
  have e' : p'.comp ι' = p₀ := by
    ext ⟨⟨g, y⟩, hy⟩ : 2
    induction g using Quotient.inductionOn with
    | _ g => exact (hp' g y _).trans (hp₀ g y hy).symm
  have f : q.comp ι = q₀ := by
    ext ⟨⟨g, y⟩, hy⟩ : 2
    induction g using Quotient.inductionOn with
    | _ g => exact (hq g y _).trans (hq₀ g y hy).symm
  have f' : q'.comp ι' = q₀ := by
    ext ⟨⟨g, y⟩, hy⟩ : 2
    induction g using Quotient.inductionOn with
    | _ g => exact (hq' g y _).trans (hq₀ g y hy).symm
  apply hinj
  rw [← h n i k p q hk hp hq ((TopCat.singularHomology R i).map (TopCat.ofHom ι) z) c
      (by rw [← map_comp_apply, e, hz]),
    ← h' n i k p' q' hk hp' hq' ((TopCat.singularHomology R i).map (TopCat.ofHom ι') z) c
      (by rw [← map_comp_apply, e', hz]), ← map_comp_apply, ← map_comp_apply, f, f']

end General

section Deck

variable {G 𝔤 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace 𝔤] [MulAction G 𝔤] {B T : Subgroup G} {𝔟 𝔱 : Set 𝔤}

/-- The map `gT ↦ gn⁻¹B`, for `T ≤ B` and `n` in the normaliser of `T`. -/
def deck (hTB : T ≤ B) (n : Subgroup.normalizer (T : Set G)) : C(FlagVariety T, FlagVariety B) where
  toFun := Quotient.lift (fun g : G => ((g * (n : G)⁻¹ : G) : FlagVariety B)) fun a b hab =>
    QuotientGroup.eq.2 (by
      have h := (Subgroup.mem_normalizer_iff.1 n.2 (a⁻¹ * b)).1 (QuotientGroup.leftRel_apply.1 hab)
      have : (a * (n : G)⁻¹)⁻¹ * (b * (n : G)⁻¹) = (n : G) * (a⁻¹ * b) * (n : G)⁻¹ := by group
      rw [this]
      exact hTB h)
  continuous_toFun := Continuous.quotient_lift (by fun_prop) _

@[simp] theorem deck_mk (hTB : T ≤ B) (n : Subgroup.normalizer (T : Set G)) (g : G) :
    deck hTB n (g : FlagVariety T) = ((g * (n : G)⁻¹ : G) : FlagVariety B) := rfl

/-- The map `(gT, y) ↦ (gn⁻¹B, y)` from the regular part over `U` to the resolution over `V`. -/
def deckOver (hTB : T ≤ B) (h𝔱 : 𝔱 ⊆ 𝔟) (n : Subgroup.normalizer (T : Set G))
    (hn : ∀ y ∈ 𝔱, (n : G) • y ∈ 𝔱) {U V : Set 𝔤} (hUV : U ⊆ V) :
    C(↥(springerResolution T 𝔱 U), ↥(springerResolution B 𝔟 V)) where
  toFun y := ⟨(deck hTB n y.1.1, y.1.2), by
    obtain ⟨g, hga, hg⟩ := y.2.1
    refine ⟨⟨g * (n : G)⁻¹, ?_, h𝔱 ?_⟩, hUV y.2.2⟩
    · rw [← hga, deck_mk]
    · rw [_root_.mul_inv_rev, inv_inv, mul_smul]
      exact hn _ hg⟩
  continuous_toFun := by fun_prop

end Deck

open Classical in
/-- The Springer representation of `GL₂(ℂ)`: on the second homology of the projective line, the
fibre over zero, the Weyl group acts by its sign, and on the homology of the other fibres and in the
other degrees trivially. -/
def springerGlTwo :
    SpringerRepresentation ℤ borel torus borelAlgebra regularTorus nilpotentCone where
  rep x i := if x = 0 ∧ i = 2 then signRep ℤ _ else Representation.trivial ℤ _ _
  rep_zero x w := by
    rw [if_neg fun h => absurd h.2 (by decide)]
    rfl
  rep_equivariant g x i φ hφ w c := by
    have hc : (g • x = 0 ∧ i = 2) ↔ (x = 0 ∧ i = 2) := by rw [GlTwo.smul_eq_zero_iff]
    by_cases h : x = 0 ∧ i = 2
    · rw [if_pos h, if_pos (hc.2 h)]
      exact map_signRep (ModuleCat.Hom.hom _) w c
    · rw [if_neg h, if_neg (mt hc.1 h)]
      rfl
  rep_deck x hx V hV hxV := by
    by_cases hx0 : x = 0
    · subst hx0
      obtain ⟨U, hUV, hU, h0U, hst⟩ := exists_nhd_zero hV hxV
      refine ⟨U, hUV, hU, h0U, fun n i k p q hk hp hq z c hzc => ?_⟩
      have hpq : ∀ w, ∃ g : GL (Fin 2) ℂ, (p w).1 = ((g : FlagVariety borel), w.1.2) ∧
          (q w).1 = (((g * (n : GL (Fin 2) ℂ)⁻¹ : GL (Fin 2) ℂ) : FlagVariety borel), w.1.2) := by
        rintro ⟨⟨a, y⟩, hy⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
        exact ⟨g, hp g y hy, hq g y hy⟩
      by_cases hn : (n : GL (Fin 2) ℂ) ∈ torus
      · have h1 : (n : Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ)) ⧸
            torus.subgroupOf (Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ)))) = 1 :=
          (QuotientGroup.eq_one_iff n).2 (Subgroup.mem_subgroupOf.2 hn)
        have h2 : q = p := ContinuousMap.ext fun w => Subtype.ext (by
          obtain ⟨g, hpw, hqw⟩ := hpq w
          rw [hpw, hqw]
          refine Prod.ext (QuotientGroup.eq.2 ?_) rfl
          rw [_root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]
          exact torus_le_borel hn)
        rw [h1, map_one, h2]
        exact hzc
      · let pr : C(↥(springerResolution borel borelAlgebra V), FlagVariety borel) :=
          ⟨fun y => y.1.1, by fun_prop⟩
        let κ : C(FlagVariety borel, ↥(springerResolution borel borelAlgebra V)) :=
          ⟨fun a => ⟨(a, 0), ⟨a.out, QuotientGroup.out_eq' a, by
            rw [(GlTwo.smul_eq_zero_iff _ _).2 rfl]
            rfl⟩, hxV⟩, by fun_prop⟩
        have hP := map_eq_zero_section κ (fun _ => rfl) pr (fun _ => rfl) p (fun w t => by
          obtain ⟨g, hpw, -⟩ := hpq w
          rw [hpw]
          exact hst _ w.2.2 t) i z
        have hQ := map_eq_zero_section κ (fun _ => rfl) pr (fun _ => rfl) q (fun w t => by
          obtain ⟨g, -, hqw⟩ := hpq w
          rw [hqw]
          exact hst _ w.2.2 t) i z
        rw [hQ]
        by_cases hi : i = 2
        · subst hi
          rw [if_pos ⟨rfl, rfl⟩, map_quotient_of_ne mem_borel (pr.comp p) (pr.comp q) ?_ z, map_neg,
            ← hP, hzc, signRep_apply ℤ n hn, map_neg]
          intro w hw
          obtain ⟨g, hpw, hqw⟩ := hpq w
          have h1 : (g : FlagVariety borel) =
              ((g * (n : GL (Fin 2) ℂ)⁻¹ : GL (Fin 2) ℂ) : FlagVariety borel) :=
            (congrArg Prod.fst hpw).symm.trans (hw.trans (congrArg Prod.fst hqw))
          have h2 := QuotientGroup.eq.1 h1
          rw [inv_mul_cancel_left] at h2
          exact hn (mem_torus_of_mem_borel n.2 (borel.inv_mem_iff.1 h2))
        · rw [if_neg fun h => hi h.2]
          refine Eq.trans (congrArg _ ?_) (hP.symm.trans hzc)
          by_cases h0 : i = 0
          · subst h0
            have := pathConnectedSpace_quotient mem_borel
            exact map_zero_eq _ _ z
          · have := subsingleton_homology_quotient mem_borel h0 hi
            exact Subsingleton.elim _ _
    · obtain ⟨U, hUV, hU, hxU, hh⟩ := exists_nhd_nilpotent hx hx0 hV hxV
      refine ⟨U, hUV, hU, hxU, fun n i k p q hk hp hq z c hzc => ?_⟩
      rw [if_neg fun h => hx0 h.1]
      refine (map_eq_of_homotopic i (hh q p ?_ ?_) z).trans hzc
      · rintro ⟨⟨a, y⟩, hy⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
        rw [hq g y hy]
        exact hy.2
      · rintro ⟨⟨a, y⟩, hy⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
        rw [hp g y hy]
        exact hy.2

/-- **The simple reflection acts by `-1` on the second homology of the projective line**, for every
Springer representation of `GL₂(ℂ)`. -/
theorem rep_two (S : SpringerRepresentation ℤ borel torus borelAlgebra regularTorus nilpotentCone)
    (n : Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ))) (hn : (n : GL (Fin 2) ℂ) ∉ torus) (c) :
    S.rep 0 2 n c = -c := by
  obtain ⟨U, -, hU, h0U, h⟩ := S.rep_deck 0 IsNilpotent.zero Set.univ isOpen_univ (Set.mem_univ _)
  -- a small multiple of the projection to a line lies in `U`, for all lines at once
  obtain ⟨r, hr, hrU⟩ : ∃ r : ℝ, r ≠ 0 ∧ ∀ a, GlTwo.mk (r • (projection a).mat) ∈ U := by
    have := compactSpace_quotient mem_borel
    have hc : Continuous fun p : ℝ × FlagVariety borel => GlTwo.mk (p.1 • (projection p.2).mat) :=
      GlTwo.continuous_mk (continuous_fst.smul (GlTwo.continuous_mat.comp
        (projection.continuous.comp continuous_snd)))
    obtain ⟨v, w, hv, -, hv0, hw, hvw⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : ℝ))) (isCompact_univ (X := FlagVariety borel))
      (hU.preimage hc) (by
        rintro ⟨s, a⟩ ⟨hs, -⟩
        rw [Set.mem_singleton_iff] at hs
        subst hs
        change GlTwo.mk ((0 : ℝ) • (projection a).mat) ∈ U
        rwa [zero_smul])
    obtain ⟨r, hr, hrv⟩ := (Metric.isOpen_iff.1 hv 0 (hv0 rfl))
    refine ⟨r / 2, (half_pos hr).ne', fun a =>
      hvw (Set.mk_mem_prod (a := r / 2) (b := a) (hrv ?_) (hw (Set.mem_univ a)))⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hmem : ∀ g, (frame g)⁻¹ • GlTwo.mk (r • (projection (g : FlagVariety borel)).mat) =
      ⟨diagonal ![(r : ℂ), 0]⟩ := fun g => by
    have hd : diagonal ![(r : ℂ), 0] = r • diagonal ![(1 : ℂ), 0] := by
      rw [← diagonal_smul]
      congr 1
      ext i
      fin_cases i <;> simp
    rw [inv_smul_eq_iff]
    refine GlTwo.ext ?_
    rw [GlTwo.mat_smul, hd, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  let sec : C(FlagVariety borel, ↥(springerResolution torus regularTorus U)) :=
    ⟨fun a => ⟨(orthogonalLine a, GlTwo.mk (r • (projection a).mat)), by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      refine ⟨⟨frame g, rfl, ?_⟩, hrU _⟩
      change (frame g)⁻¹ • GlTwo.mk (r • (projection (g : FlagVariety borel)).mat) ∈ regularTorus
      rw [hmem]
      exact ⟨by simp, by simp, by simpa using hr⟩⟩, by
      exact (orthogonalLine.continuous.prodMk (GlTwo.continuous_mk
        ((GlTwo.continuous_mat.comp projection.continuous).const_smul r))).subtype_mk _⟩
  let κ : C(FlagVariety borel, ↥(springerResolution borel borelAlgebra Set.univ)) :=
    ⟨fun a => ⟨(a, 0), ⟨a.out, QuotientGroup.out_eq' a, by
      rw [(GlTwo.smul_eq_zero_iff _ _).2 rfl]
      rfl⟩, Set.mem_univ _⟩, by fun_prop⟩
  let pr : C(↥(springerResolution borel borelAlgebra Set.univ), FlagVariety borel) :=
    ⟨fun y => y.1.1, by fun_prop⟩
  let p := deckOver torus_le_borel regularTorus_subset 1
    (fun _ hy => smul_mem_regularTorus (one_mem _) hy) (Set.subset_univ U)
  let q := deckOver torus_le_borel regularTorus_subset n
    (fun _ hy => smul_mem_regularTorus n.2 hy) (Set.subset_univ U)
  have hp : pr.comp (p.comp sec) = ContinuousMap.id _ := ContinuousMap.ext fun a => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    change ((frame g * (1 : GL (Fin 2) ℂ)⁻¹ : GL (Fin 2) ℂ) : FlagVariety borel) = g
    rw [inv_one, mul_one, frame_mk]
  have hq : ∀ a, ContinuousMap.id _ a ≠ pr.comp (q.comp sec) a := fun a ha => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    have h1 : (frame g)⁻¹ * (frame g * (n : GL (Fin 2) ℂ)⁻¹) ∈ borel :=
      QuotientGroup.eq.1 ((frame_mk g).trans ha)
    rw [inv_mul_cancel_left] at h1
    exact hn (mem_torus_of_mem_borel n.2 (borel.inv_mem_iff.1 h1))
  have key := congrArg ((TopCat.singularHomology ℤ 2).map (TopCat.ofHom pr))
    (h n 2 (κ.comp ofZeroFibre) p q (fun _ => rfl) (fun g y _ => by
      change (((g * (1 : GL (Fin 2) ℂ)⁻¹ : GL (Fin 2) ℂ) : FlagVariety borel), y) = _
      rw [inv_one, mul_one]) (fun _ _ _ => rfl)
      ((TopCat.singularHomology ℤ 2).map (TopCat.ofHom sec)
        ((TopCat.singularHomology ℤ 2).map (TopCat.ofHom ofZeroFibre) c)) c (by
      rw [← map_comp_apply, map_eq_zero_section κ (fun _ => rfl) pr (fun _ => rfl) (p.comp sec)
        (fun _ _ => Set.mem_univ _), hp, map_id_apply, ← map_comp_apply]))
  rw [← map_comp_apply, ← map_comp_apply, ← map_comp_apply, ← map_comp_apply] at key
  have key' : (TopCat.singularHomology ℤ 2).map (TopCat.ofHom (pr.comp (q.comp sec)))
      ((TopCat.singularHomology ℤ 2).map (TopCat.ofHom ofZeroFibre) c) =
        (TopCat.singularHomology ℤ 2).map (TopCat.ofHom ofZeroFibre) (S.rep 0 2 n c) := by
    rw [← map_comp_apply]
    exact key
  rw [map_quotient_of_ne mem_borel _ _ hq, map_id_apply] at key'
  rw [← map_toZeroFibre 2 (S.rep 0 2 n c), ← key', map_neg, map_toZeroFibre]

/-- **There is only one Springer representation of `GL₂(ℂ)`.** -/
theorem rep_eq (S : SpringerRepresentation ℤ borel torus borelAlgebra regularTorus nilpotentCone)
    (x : GlTwo) (i : ℕ) (w) (c) : S.rep x i w c = springerGlTwo.rep x i w c := by
  by_cases hi : i = 0
  · subst hi
    rw [S.rep_zero, springerGlTwo.rep_zero]
  by_cases hx0 : x = 0
  · subst hx0
    by_cases h2 : i = 2
    · subst h2
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
      by_cases hn : (n : GL (Fin 2) ℂ) ∈ torus
      · have h1 : (n : Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ)) ⧸
            torus.subgroupOf (Subgroup.normalizer (torus : Set (GL (Fin 2) ℂ)))) = 1 :=
          (QuotientGroup.eq_one_iff n).2 (Subgroup.mem_subgroupOf.2 hn)
        rw [h1, map_one, map_one]
      · rw [rep_two S n hn, rep_two springerGlTwo n hn]
    · have := subsingleton_homology_quotient mem_borel hi h2
      rw [← map_toZeroFibre i (S.rep 0 i w c), ← 
        map_toZeroFibre i (springerGlTwo.rep 0 i w c)]
      exact congrArg _ (Subsingleton.elim _ _)
  · have := subsingleton_fibre hx0
    have := AlgebraicTopology.subsingleton_singularHomology_of_totallyDisconnectedSpace
      (ModuleCat.of ℤ ℤ) hi ↥{y : FlagVariety borel |
        (y, x) ∈ springerResolution borel borelAlgebra nilpotentCone}
    exact this.elim _ _

end SpringerRepresentationSanity
