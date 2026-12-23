import Canon.Skein.Cluster.FockGoncharov.LanglandsDualSpace
import Canon.Lemmas.Cluster.FrozenRankTwo
import Canon.Lemmas.Cluster.SeedClass
import Mathlib.CategoryTheory.Groupoid.Discrete

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace ClusterEnsemble.LanglandsDualSpaceSanity

open LatticeSeed Seed

/-- The seed `B₂`: `ε = !![0, 2; -1, 0]`, `d = (1, 2)`, nothing frozen. -/
def sB2 : Seed (Fin 2) where
  frozen := ∅
  ε := !![0, 2; -1, 0]
  ε_int i j _ := ⟨(!![0, 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j, by
    fin_cases i <;> fin_cases j <;> simp⟩
  d := ![1, 2]
  d_pos i := by fin_cases i <;> decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The seed `C₂`: `ε = !![0, 1; -2, 0]`, `d = (2, 1)`, nothing frozen. -/
def sC2 : Seed (Fin 2) where
  frozen := ∅
  ε := !![0, 1; -2, 0]
  ε_int i j _ := ⟨(!![0, 1; -2, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j, by
    fin_cases i <;> fin_cases j <;> simp⟩
  d := ![2, 1]
  d_pos i := by fin_cases i <;> decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- `sB2∨ = sC2`: `D = 2`, `d∨ = (2, 1)`, `ε∨₀₁ = −ε₁₀ = 1`, `ε∨₁₀ = −ε₀₁ = −2`. -/
theorem langlandsDual_sB2 : sB2.langlandsDual = sC2 := by
  have hD : Finset.univ.lcm ![(1 : ℤ), 2] = 2 := by decide
  ext i j
  · rfl
  · fin_cases i <;> fin_cases j <;> simp [Seed.langlandsDual, chiralDual, transpose, sB2, sC2]
  · fin_cases i <;> simp [Seed.langlandsDual, chiralDual, transpose, sB2, sC2, hD]

/-- `sC2∨ = sB2`: `D = 2`, `d∨ = (1, 2)`, `ε∨₀₁ = 2`, `ε∨₁₀ = −1`. -/
theorem langlandsDual_sC2 : sC2.langlandsDual = sB2 := by
  have hD : Finset.univ.lcm ![(2 : ℤ), 1] = 2 := by decide
  ext i j
  · rfl
  · fin_cases i <;> fin_cases j <;> simp [Seed.langlandsDual, chiralDual, transpose, sB2, sC2]
  · fin_cases i <;> simp [Seed.langlandsDual, chiralDual, transpose, sB2, sC2, hD]

/-- At `d_i = 1`: `D = 1`, `d∨ = 1`, and `ε∨_ij = −ε_ji = ε_ij`, since `ε` is skew. -/
theorem langlandsDual_of_d_eq_one {I : Type} [Fintype I] (s : Seed I) (h : ∀ i, s.d i = 1) :
    s.langlandsDual = s := by
  have hD : Finset.univ.lcm s.d = 1 :=
    Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_lcm)
      (Finset.lcm_dvd fun i _ => by rw [h i])
  ext i j
  · rfl
  · show -s.ε j i = s.ε i j
    have := s.skew i j
    rw [h i, h j, Int.cast_one, div_one, div_one] at this
    linarith
  · show Finset.univ.lcm s.d / s.d i = s.d i
    rw [hD, h i]; rfl

/-- The form of `toLatticeSeed` on the standard basis: `(e_a, e_b) = ε_ab d_b⁻¹`. -/
theorem form_basis {I : Type} [Fintype I] [DecidableEq I] (s : Seed I) (a b : I) :
    s.toLatticeSeed.form (s.toLatticeSeed.basis a) (s.toLatticeSeed.basis b) = s.ε a b / s.d b := by
  simp only [Seed.toLatticeSeed, Pi.basisFun_apply, LinearMap.mk₂_apply, Pi.single_apply,
    Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `toLatticeSeed` carries `ε`, `d` and `I₀`: its coordinate form is the seed itself. -/
theorem toSeed_toLatticeSeed {I : Type} [Fintype I] [DecidableEq I] (s : Seed I) :
    s.toLatticeSeed.toSeed = s := by
  ext i j
  · rfl
  · show s.toLatticeSeed.form (s.toLatticeSeed.basis i) (s.toLatticeSeed.basis j) * s.d j = _
    rw [form_basis, div_mul_cancel₀ _ (by exact_mod_cast (s.d_pos j).ne')]
  · rfl

/-- A seed isomorphism preserves `D = l.c.m.{d_i}`. -/
theorem lcm_eq_of_iso {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    {u t : LatticeSeed I Λ} (e : u.Iso t) : Finset.univ.lcm t.d = Finset.univ.lcm u.d :=
  Int.dvd_antisymm (Int.nonneg_of_normalize_eq_self Finset.normalize_lcm)
    (Int.nonneg_of_normalize_eq_self Finset.normalize_lcm)
    (Finset.lcm_dvd fun b _ => by
      rw [← e.σ.apply_symm_apply b, e.d_eq]; exact Finset.dvd_lcm (Finset.mem_univ _))
    (Finset.lcm_dvd fun a _ => by rw [← e.d_eq a]; exact Finset.dvd_lcm (Finset.mem_univ _))

/-- The dual of a seed isomorphism `σ : u → t` is a seed isomorphism `σ : u∨ → t∨`. -/
theorem nonempty_iso_langlandsDual {I : Type} [Fintype I] [DecidableEq I]
    {u t : LatticeSeed I (I → ℤ)} (e : u.Iso t) :
    Nonempty (u.toSeed.langlandsDual.toLatticeSeed.Iso t.toSeed.langlandsDual.toLatticeSeed) :=
  ⟨{ σ := e.σ
     frozen_iff := e.frozen_iff
     d_eq := fun a => by
       show Finset.univ.lcm t.d / t.d (e.σ a) = Finset.univ.lcm u.d / u.d a
       rw [lcm_eq_of_iso e, e.d_eq]
     form_eq := fun a b => by
       rw [form_basis, form_basis]
       show -(t.form (t.basis (e.σ b)) (t.basis (e.σ a)) * t.d (e.σ a)) /
           ((Finset.univ.lcm t.d / t.d (e.σ b) : ℤ) : ℚ) =
         -(u.form (u.basis b) (u.basis a) * u.d a) / ((Finset.univ.lcm u.d / u.d b : ℤ) : ℚ)
       rw [e.form_eq, e.d_eq, e.d_eq, lcm_eq_of_iso e] }⟩

/-- The dual is consistent with mutations (pdf p. 10): `μ_k(u∨)` and `(μ_k u)∨` have the same
`ε`, `d` and `I₀`, so the identity permutation is a seed isomorphism between them. -/
theorem nonempty_iso_mutate_langlandsDual {I : Type} [Fintype I] [DecidableEq I]
    (u : LatticeSeed I (I → ℤ)) (k : I) (hk : k ∉ u.frozen) :
    Nonempty ((u.toSeed.langlandsDual.toLatticeSeed.mutate k hk).Iso
      (u.mutate k hk).toSeed.langlandsDual.toLatticeSeed) := by
  refine ⟨{ σ := 1, frozen_iff := fun _ => Iff.rfl, d_eq := fun _ => rfl, form_eq := fun a b => ?_ }⟩
  set v := u.toSeed.langlandsDual.toLatticeSeed with hvdef
  have hD : ∀ x, u.d x ∣ Finset.univ.lcm u.d := fun x => Finset.dvd_lcm (Finset.mem_univ x)
  have hd : ∀ x, (u.d x : ℚ) ≠ 0 := fun x => by exact_mod_cast (u.d_pos x).ne'
  have hn : ∀ x, ∃ n : ℤ, u.form (u.basis x) (u.basis k) * u.d k = n :=
    fun x => u.integral x k fun h => hk h.2
  have hm : ∀ x, ∃ m : ℤ, u.form (u.basis k) (u.basis x) * u.d x = m :=
    fun x => u.integral k x fun h => hk h.1
  choose n hn using hn
  choose m hm using hm
  have hu : ∀ x, ⌊u.toSeed.ε x k⌋ = n x := fun x => by
    rw [show u.toSeed.ε x k = n x from hn x, Int.floor_intCast]
  have hv : ∀ x, ⌊v.toSeed.ε x k⌋ = -m x := fun x => by
    have : v.toSeed.ε x k = ((-m x : ℤ) : ℚ) := by
      show v.form (v.basis x) (v.basis k) * (u.toSeed.langlandsDual.d k : ℚ) = _
      rw [hvdef, form_basis,
        div_mul_cancel₀ _ (by exact_mod_cast (u.toSeed.langlandsDual.d_pos k).ne')]
      show -(u.form (u.basis k) (u.basis x) * u.d x) = _
      rw [hm]; push_cast; ring
    rw [this, Int.floor_intCast]
  have hc : ∀ x, (max (-(m x : ℚ)) 0) * u.d k = max (n x : ℚ) 0 * u.d x := fun x => by
    rw [max_mul_of_nonneg _ _ (by exact_mod_cast (u.d_pos k).le),
      max_mul_of_nonneg _ _ (by exact_mod_cast (u.d_pos x).le), zero_mul, zero_mul, ← hm, ← hn,
      u.form_skew (u.basis k)]
    congr 1; ring
  have hf : ∀ x y, v.form (v.basis x) (v.basis y) =
      u.form (u.basis x) (u.basis y) * u.d x * u.d y / Finset.univ.lcm u.d := fun x y => by
    rw [hvdef, form_basis]
    show -(u.form (u.basis y) (u.basis x) * u.d x) / ((Finset.univ.lcm u.d / u.d y : ℤ) : ℚ) = _
    rw [Int.cast_div (hD y) (hd y), u.form_skew (u.basis y)]
    field_simp
  have hkk : u.form (u.basis k) (u.basis k) = 0 := by
    linarith [u.form_skew (u.basis k) (u.basis k)]
  rw [form_basis]
  show -(u.form (u.mutationAut k (u.basis b)) (u.mutationAut k (u.basis a)) * u.d a) /
      ((Finset.univ.lcm u.d / u.d b : ℤ) : ℚ) =
    v.form (v.mutationAut k (v.basis a)) (v.mutationAut k (v.basis b))
  rw [Int.cast_div (hD b) (hd b)]
  simp only [mutationAut_basis, hu, hv]
  set D : ℤ := Finset.univ.lcm u.d
  have e1 := u.form_skew (u.basis b) (u.basis a)
  have e2 := u.form_skew (u.basis b) (u.basis k)
  have e3 := u.form_skew (u.basis k) (u.basis a)
  have hca := hc a
  have hcb := hc b
  by_cases ha : a = k <;> by_cases hb : b = k
  · subst ha; subst hb
    simp only [if_true, map_neg, LinearMap.neg_apply, neg_neg, hf, hkk]
    ring
  all_goals
    simp only [ha, hb, if_true, if_false, map_add, map_neg, map_zsmul, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.smul_apply, hf]
    simp only [zsmul_eq_mul, div_div_eq_mul_div]
    push_cast
  · rw [ha] at e1
    linear_combination (↑(u.d k) * ↑(u.d b) / (D : ℚ)) * e1
      + ((max (↑(n b)) 0 * ↑(u.d k) * ↑(u.d b) + max (-↑(m b)) 0 * ↑(u.d k) * ↑(u.d k)) /
        (D : ℚ)) * hkk
  · rw [hb] at e1
    linear_combination (↑(u.d k) * ↑(u.d a) / (D : ℚ)) * e1
      + ((max (↑(n a)) 0 * ↑(u.d a) * ↑(u.d k) + max (-↑(m a)) 0 * ↑(u.d k) * ↑(u.d k)) /
        (D : ℚ)) * hkk
  · linear_combination (-(↑(u.d a) * ↑(u.d b)) / (D : ℚ)) * e1
      + (-(max (↑(n a)) 0 * ↑(u.d a) * ↑(u.d b)) / (D : ℚ)) * e2
      + (-(max (↑(n b)) 0 * ↑(u.d a) * ↑(u.d b)) / (D : ℚ)) * e3
      + (-(↑(u.d a) * u.form (u.basis a) (u.basis k)) / (D : ℚ)) * hcb
      + (-(↑(u.d b) * u.form (u.basis k) (u.basis b)) / (D : ℚ)) * hca
      + (-(max (↑(n a)) 0 * max (↑(n b)) 0 * ↑(u.d a) * ↑(u.d b) + max (-↑(m a)) 0 *
        max (-↑(m b)) 0 * ↑(u.d k) * ↑(u.d k)) / (D : ℚ)) * hkk

/-- The class in `G` of an elementary seed transformation. -/
def stepHom {I : Type} [Fintype I] [DecidableEq I] {u t : LatticeSeed I (I → ℤ)}
    (e : u.ClusterStep t) : (⟨⟨u⟩⟩ : ClusterModularGroupoid I (I → ℤ)) ⟶ ⟨⟨t⟩⟩ :=
  (CategoryTheory.Quotient.functor _).map ((Quiver.FreeGroupoid.of _).map e)

/-- The dual of a step's end is equivalent to the dual of its start (pdf p. 10: consistent with
mutations): a mutation `μ_k` goes to `μ_k` followed by the isomorphism `σ = 1`, and an
isomorphism `σ` goes to `σ`. -/
theorem mk_langlandsDual_eq_of_step {I : Type} [Fintype I] [DecidableEq I]
    {u t : LatticeSeed I (I → ℤ)} (e : u.ClusterStep t) :
    CategoryTheory.ConnectedComponents.mk
        (⟨⟨u.toSeed.langlandsDual.toLatticeSeed⟩⟩ : ClusterModularGroupoid I (I → ℤ)) =
      CategoryTheory.ConnectedComponents.mk ⟨⟨t.toSeed.langlandsDual.toLatticeSeed⟩⟩ := by
  cases e with
  | mutate k hk =>
    obtain ⟨φ⟩ := nonempty_iso_mutate_langlandsDual u k hk
    exact _root_.Quotient.sound' (Zigzag.of_hom_hom
      (stepHom (ClusterStep.mutate (s := u.toSeed.langlandsDual.toLatticeSeed) k hk))
      (stepHom (ClusterStep.iso φ)))
  | iso e =>
    obtain ⟨φ⟩ := nonempty_iso_langlandsDual e
    exact _root_.Quotient.sound' (Zigzag.of_hom (stepHom (ClusterStep.iso φ)))

/-- `|i| = |j|` implies `|i∨| = |j∨|`: a morphism `s → t` of the free groupoid of seed
transformations gives equal classes of the duals. -/
theorem mk_langlandsDual_eq {I : Type} [Fintype I] [DecidableEq I] {s t : Seed I}
    (h : Nonempty ((⟨s.toLatticeSeed⟩ : Quiver.FreeGroupoid (LatticeSeed I (I → ℤ))) ⟶
      ⟨t.toLatticeSeed⟩)) :
    CategoryTheory.ConnectedComponents.mk
        (⟨⟨s.langlandsDual.toLatticeSeed⟩⟩ : ClusterModularGroupoid I (I → ℤ)) =
      CategoryTheory.ConnectedComponents.mk ⟨⟨t.langlandsDual.toLatticeSeed⟩⟩ := by
  let F : LatticeSeed I (I → ℤ) ⥤q
      Discrete (CategoryTheory.ConnectedComponents (ClusterModularGroupoid I (I → ℤ))) :=
    { obj := fun u => ⟨CategoryTheory.ConnectedComponents.mk ⟨⟨u.toSeed.langlandsDual.toLatticeSeed⟩⟩⟩
      map := fun e => eqToHom (congrArg Discrete.mk (mk_langlandsDual_eq_of_step e)) }
  obtain ⟨f⟩ := h
  have h' : CategoryTheory.ConnectedComponents.mk
        (⟨⟨s.toLatticeSeed.toSeed.langlandsDual.toLatticeSeed⟩⟩ :
          ClusterModularGroupoid I (I → ℤ)) =
      CategoryTheory.ConnectedComponents.mk ⟨⟨t.toLatticeSeed.toSeed.langlandsDual.toLatticeSeed⟩⟩ :=
    Discrete.eq_of_hom ((Quiver.FreeGroupoid.lift F).map f)
  rwa [toSeed_toLatticeSeed, toSeed_toLatticeSeed] at h'

/-- A positive space over a component of `G`, built as `SpacesAndSchemes` builds it, depends
only on the component. -/
theorem positiveSpace_congr {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    {j j' : CategoryTheory.ConnectedComponents (ClusterModularGroupoid I Λ)} (h : j = j')
    (c : IsPreconnected j.Component) (c' : IsPreconnected j'.Component)
    (Q : ClusterModularGroupoid I Λ ⥤ PositiveTorus.Birational) :
    @PositiveSpace.mk j.Component
      (Groupoid.ofFullyFaithfulToGroupoid _ (ObjectProperty.fullyFaithfulι _)) c
      (j.objectProperty.ι ⋙ Q) =
    @PositiveSpace.mk j'.Component
      (Groupoid.ofFullyFaithfulToGroupoid _ (ObjectProperty.fullyFaithfulι _)) c'
      (j'.objectProperty.ι ⋙ Q) := by
  subst h; rfl

/-- `A∨`, `X∨` are the spaces of `SpacesAndSchemes` at the
lattice seed of `s∨`.
Catalogue: qt-not-notation-for-a-positive-space-and-its-langlands-dual-positiv. -/
theorem langlandsDualPositiveSpaces_eq {I : Type} [Fintype I] [DecidableEq I] (s : Seed I) :
    langlandsDualAPositiveSpace s = s.langlandsDual.toLatticeSeed.aPositiveSpace ∧
      langlandsDualXPositiveSpace s = s.langlandsDual.toLatticeSeed.xPositiveSpace :=
  ⟨rfl, rfl⟩

/-- With `d` not constant: at `B₂`, `A∨` and `X∨` are the spaces of `C₂`. The
computation `sB2∨ = sC2` runs through `D = 2`, `d∨ = (2, 1)`, `ε∨₀₁ = 1`, `ε∨₁₀ = −2`.
Catalogue: qt-not-notation-for-a-positive-space-and-its-langlands-dual-positiv. -/
theorem langlandsDualPositiveSpaces_sB2 :
    langlandsDualAPositiveSpace sB2 = sC2.toLatticeSeed.aPositiveSpace ∧
      langlandsDualXPositiveSpace sB2 = sC2.toLatticeSeed.xPositiveSpace := by
  unfold langlandsDualAPositiveSpace langlandsDualXPositiveSpace
  rw [langlandsDual_sB2]
  exact ⟨rfl, rfl⟩

/-- At `d_i = 1`: `A∨ = A` and `X∨ = X`, since `s∨ = s`.
Catalogue: qt-not-notation-for-a-positive-space-and-its-langlands-dual-positiv. -/
theorem langlandsDualPositiveSpaces_of_d_eq_one {I : Type} [Fintype I] [DecidableEq I]
    (s : Seed I) (h : ∀ i, s.d i = 1) :
    langlandsDualAPositiveSpace s = s.toLatticeSeed.aPositiveSpace ∧
      langlandsDualXPositiveSpace s = s.toLatticeSeed.xPositiveSpace := by
  unfold langlandsDualAPositiveSpace langlandsDualXPositiveSpace
  rw [langlandsDual_of_d_eq_one s h]
  exact ⟨rfl, rfl⟩

/-- T4 (the involution, exact here since the gcd of `d` is `1`): the dual spaces of `sB2∨` are
the spaces of `sB2`, through `sC2∨ = sB2`.
Catalogue: qt-not-notation-for-a-positive-space-and-its-langlands-dual-positiv. -/
theorem langlandsDualPositiveSpaces_langlandsDual_sB2 :
    langlandsDualAPositiveSpace sB2.langlandsDual = sB2.toLatticeSeed.aPositiveSpace ∧
      langlandsDualXPositiveSpace sB2.langlandsDual = sB2.toLatticeSeed.xPositiveSpace := by
  unfold langlandsDualAPositiveSpace langlandsDualXPositiveSpace
  rw [langlandsDual_sB2, langlandsDual_sC2]
  exact ⟨rfl, rfl⟩

/-- Class independence: if `s` and `t` are joined by seed transformations, their dual spaces
agree (`|i| = |j|` implies `|i∨| = |j∨|`).
Catalogue: qt-not-notation-for-a-positive-space-and-its-langlands-dual-positiv. -/
theorem langlandsDualPositiveSpaces_eq_of_hom {I : Type} [Fintype I] [DecidableEq I]
    (s t : Seed I)
    (h : Nonempty ((⟨s.toLatticeSeed⟩ : Quiver.FreeGroupoid (LatticeSeed I (I → ℤ))) ⟶
      ⟨t.toLatticeSeed⟩)) :
    langlandsDualAPositiveSpace s = langlandsDualAPositiveSpace t ∧
      langlandsDualXPositiveSpace s = langlandsDualXPositiveSpace t :=
  ⟨positiveSpace_congr (mk_langlandsDual_eq h) _ _ _,
    positiveSpace_congr (mk_langlandsDual_eq h) _ _ _⟩

/-- The coordinate groupoid of `A∨` and of `X∨` is `G_{|i∨|}`, exposed and common.
Conjecture 4.1 needs it exposed.
Catalogue: qt-not-notation-for-a-positive-space-and-its-langlands-dual-positiv. -/
theorem langlandsDualPositiveSpaces_G {I : Type} [Fintype I] [DecidableEq I] (s : Seed I) :
    (langlandsDualAPositiveSpace s).G =
        ClusterModularGroupoid.Component s.langlandsDual.toLatticeSeed ∧
      (langlandsDualXPositiveSpace s).G =
        ClusterModularGroupoid.Component s.langlandsDual.toLatticeSeed :=
  ⟨rfl, rfl⟩

/-- The dual of `B₂` is not `B₂`, since `ε₀₁` is `1` against
`2`. It tells the seeds apart, not the spaces.
Catalogue: qt-not-notation-for-a-positive-space-and-its-langlands-dual-positiv. -/
theorem langlandsDual_sB2_ne : sB2.langlandsDual ≠ sB2 := by
  intro h
  have := congrArg (fun t : Seed (Fin 2) => t.ε 0 1) h
  simp [Seed.langlandsDual, chiralDual, transpose, sB2] at this

/-! ### The seeds of the dual spaces

The coordinate systems of the dual spaces are the seeds of the class of the dual seed.  Two
properties of seeds that no mutation and no seed isomorphism changes tell that class from the
classes of the seed, of its chiral dual and of its transpose: the multiplier at the index that
is not frozen, and the sign of the exchange matrix of a seed all of whose indices are frozen. -/

/-- The Langlands dual `A`-space of the seed `frozenB2` (multipliers `(1, 2)`, the index `1`
frozen) is the `A`-space of the class of the dual seed, with multipliers `D / d = (2, 1)`: each
of its seeds has the multiplier `2` at every index that is not frozen. -/
theorem d_eq_two_langlandsDualAPositiveSpace_frozenB2
    (α : frozenB2.langlandsDualAPositiveSpace.G) (a : Fin 2)
    (ha : a ∉ (langlandsDualAPositiveSpace.seed frozenB2 α).frozen) :
    (langlandsDualAPositiveSpace.seed frozenB2 α).d a = 2 :=
  of_mem_component _ (multiplier_iff_of_clusterStep 2)
    (forall_d_frozenB2 2 _ d_langlandsDual_frozenB2_zero) α a ha

/-- The Langlands dual `X`-space of the seed `frozenB2`: each of its seeds has the multiplier
`2` at every index that is not frozen. -/
theorem d_eq_two_langlandsDualXPositiveSpace_frozenB2
    (α : frozenB2.langlandsDualXPositiveSpace.G) (a : Fin 2)
    (ha : a ∉ (langlandsDualXPositiveSpace.seed frozenB2 α).frozen) :
    (langlandsDualXPositiveSpace.seed frozenB2 α).d a = 2 :=
  of_mem_component _ (multiplier_iff_of_clusterStep 2)
    (forall_d_frozenB2 2 _ d_langlandsDual_frozenB2_zero) α a ha

/-- The sign of the dual exchange matrix, `ε∨_ij = -ε_ji`: the seed `allFrozenB2` has
`ε = !![0, 2; -1, 0]`, multipliers `(1, 2)` and both indices frozen, so the seeds of its dual
`A`-space are the copies of the dual seed under seed isomorphisms.  In each of them the entry of
the exchange matrix at the index of multiplier `2` and the index of multiplier `1` is
`-ε_10 = 1`; for the transposed seed it would be `ε_10 = -1`. -/
theorem ε_eq_one_langlandsDualAPositiveSpace_allFrozenB2
    (α : allFrozenB2.langlandsDualAPositiveSpace.G) (a b : Fin 2)
    (ha : (langlandsDualAPositiveSpace.seed allFrozenB2 α).d a = 2)
    (hb : (langlandsDualAPositiveSpace.seed allFrozenB2 α).d b = 1) :
    (langlandsDualAPositiveSpace.seed allFrozenB2 α).toSeed.ε a b = 1 :=
  (of_mem_component _ (frozenSign_iff_of_clusterStep 1)
    (s := allFrozenB2.langlandsDual.toLatticeSeed)
    ⟨rfl, forall_ε_langlandsDual_allFrozenB2⟩ α).2 a b ha hb

/-- The same for the dual `X`-space of `allFrozenB2`. -/
theorem ε_eq_one_langlandsDualXPositiveSpace_allFrozenB2
    (α : allFrozenB2.langlandsDualXPositiveSpace.G) (a b : Fin 2)
    (ha : (langlandsDualXPositiveSpace.seed allFrozenB2 α).d a = 2)
    (hb : (langlandsDualXPositiveSpace.seed allFrozenB2 α).d b = 1) :
    (langlandsDualXPositiveSpace.seed allFrozenB2 α).toSeed.ε a b = 1 :=
  (of_mem_component _ (frozenSign_iff_of_clusterStep 1)
    (s := allFrozenB2.langlandsDual.toLatticeSeed)
    ⟨rfl, forall_ε_langlandsDual_allFrozenB2⟩ α).2 a b ha hb

/-! ### The tori of the dual spaces

The dual `X`-space is glued from the `X`-tori and the dual `A`-space from the `A`-tori.  For the
seed of rank one, which is its own dual, the coordinate changes of the first are monomial
(`X ↦ X⁻¹`) and a coordinate change of the second is not (`A ↦ 2 / A`). -/

/-- Every coordinate change of the dual `X`-space of the seed of rank one pulls every character
back to a character. -/
theorem exists_pullback_langlandsDualXPositiveSpace_rankOneSeed
    (α β : rankOneSeed.langlandsDualXPositiveSpace.G) (f : α ⟶ β)
    (v : (rankOneSeed.langlandsDualXPositiveSpace.ψ.obj β).Λ) :
    ∃ w : (rankOneSeed.langlandsDualXPositiveSpace.ψ.obj α).Λ,
      PositiveBirationalIso.pullback (rankOneSeed.langlandsDualXPositiveSpace.ψ.map f)
        (algebraMap (AddMonoidAlgebra ℚ (rankOneSeed.langlandsDualXPositiveSpace.ψ.obj β).Λ)
          (torusScheme ℚ (rankOneSeed.langlandsDualXPositiveSpace.ψ.obj β).Λ).functionField
          (AddMonoidAlgebra.single v (1 : ℚ))) =
      algebraMap (AddMonoidAlgebra ℚ (rankOneSeed.langlandsDualXPositiveSpace.ψ.obj α).Λ)
        (torusScheme ℚ (rankOneSeed.langlandsDualXPositiveSpace.ψ.obj α).Λ).functionField
        (AddMonoidAlgebra.single w (1 : ℚ)) :=
  exists_pullback_xOnG_eq (langlandsDual_rankOneSeed ▸ form_rankOneSeed) α β f v

/-- Some coordinate change of the dual `A`-space of the seed of rank one pulls a character back
to a function that is not a character: the mutation pulls `A'` back to `2 / A`. -/
theorem exists_pullback_langlandsDualAPositiveSpace_rankOneSeed_ne :
    ∃ (α β : rankOneSeed.langlandsDualAPositiveSpace.G) (f : α ⟶ β)
      (v : (rankOneSeed.langlandsDualAPositiveSpace.ψ.obj β).Λ),
      ∀ w : (rankOneSeed.langlandsDualAPositiveSpace.ψ.obj α).Λ,
      PositiveBirationalIso.pullback (rankOneSeed.langlandsDualAPositiveSpace.ψ.map f)
        (algebraMap (AddMonoidAlgebra ℚ (rankOneSeed.langlandsDualAPositiveSpace.ψ.obj β).Λ)
          (torusScheme ℚ (rankOneSeed.langlandsDualAPositiveSpace.ψ.obj β).Λ).functionField
          (AddMonoidAlgebra.single v (1 : ℚ))) ≠
      algebraMap (AddMonoidAlgebra ℚ (rankOneSeed.langlandsDualAPositiveSpace.ψ.obj α).Λ)
        (torusScheme ℚ (rankOneSeed.langlandsDualAPositiveSpace.ψ.obj α).Λ).functionField
        (AddMonoidAlgebra.single w (1 : ℚ)) :=
  exists_pullback_aOnG_ne rankOneSeed.langlandsDual langlandsDual_rankOneSeed

end ClusterEnsemble.LanglandsDualSpaceSanity
