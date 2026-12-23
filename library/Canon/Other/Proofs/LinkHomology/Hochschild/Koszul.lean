import Canon.Other.Proofs.LinkHomology.Soergel.GradedBimodule
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Hochschild homology and cohomology of graded bimodules

For `R = k[x₁, …, xₙ]` and a graded `R`-bimodule `M` we define Hochschild homology and cohomology
by the complexes that the Koszul resolution of `R` over `R ⊗[k] R`, on the elements
`x_i ⊗ 1 - 1 ⊗ x_i`, gives in each degree.  A chain is a function on the subsets of the `n`
variables, supported on the subsets of one size.  The generator of the resolution indexed by a
variable has degree two, so a subset of size `j` shifts degrees by `2j`, up in homology and down
in cohomology.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon.LinkHomology

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The sign `(-1)` to the number of elements of `I` less than `i`. -/
def koszulSign (I : Finset (Fin n)) (i : Fin n) : ℤ := (-1) ^ {a ∈ I | a < i}.card

lemma koszulSign_insert_of_lt {I : Finset (Fin n)} {a b : Fin n} (hb : b ∉ I) (h : b < a) :
    koszulSign (insert b I) a = -koszulSign I a := by
  rw [koszulSign, koszulSign, Finset.filter_insert, if_pos h,
    Finset.card_insert_of_notMem (by simp [hb]), pow_succ, mul_neg_one]

lemma koszulSign_insert_of_not_lt {I : Finset (Fin n)} {a b : Fin n} (h : ¬b < a) :
    koszulSign (insert b I) a = koszulSign I a := by
  rw [koszulSign, koszulSign, Finset.filter_insert, if_neg h]

lemma koszulSign_anticomm {I : Finset (Fin n)} {a b : Fin n} (ha : a ∉ I) (hb : b ∉ I)
    (h : a ≠ b) :
    koszulSign I a * koszulSign (insert a I) b =
      -(koszulSign I b * koszulSign (insert b I) a) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [koszulSign_insert_of_lt ha h, koszulSign_insert_of_not_lt (lt_asymm h)]
    ring
  · rw [koszulSign_insert_of_lt hb h, koszulSign_insert_of_not_lt (lt_asymm h)]
    ring

namespace GradedBimodule

variable (M : GradedBimodule k n)

/-- The map `m ↦ x_i m - m x_i`. -/
def commutatorVar (i : Fin n) : M.carrier →ₗ[k] M.carrier where
  toFun x := (leftVar i - rightVar i : EnvelopingRing k n) • x
  map_add' := smul_add _
  map_smul' a x := (smul_comm _ a x)

lemma commutatorVar_comm (a b : Fin n) (x : M.carrier) :
    M.commutatorVar a (M.commutatorVar b x) = M.commutatorVar b (M.commutatorVar a x) :=
  smul_comm _ _ x

lemma commutatorVar_mem (i : Fin n) {d : ℤ} {x : M.carrier} (hx : x ∈ M.grading d) :
    M.commutatorVar i x ∈ M.grading (d + 2) := by
  change (leftVar i - rightVar i : EnvelopingRing k n) • x ∈ _
  rw [sub_smul]
  exact Submodule.sub_mem _ (M.leftVar_smul_mem i hx) (M.rightVar_smul_mem i hx)

/-- The Hochschild boundary of the Koszul complex: it sends `x ⊗ [I]` to
`∑_{i ∈ I} ± (x_i x - x x_i) ⊗ [I \ {i}]`. -/
def koszulBoundary : (Finset (Fin n) → M.carrier) →ₗ[k] Finset (Fin n) → M.carrier where
  toFun f I := ∑ i ∈ Iᶜ, koszulSign I i • M.commutatorVar i (f (insert i I))
  map_add' f g := by
    ext I
    simp [Finset.sum_add_distrib]
  map_smul' c f := by
    ext I
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ c _

/-- The Hochschild coboundary of the Koszul complex, transpose to `koszulBoundary`. -/
def koszulCoboundary : (Finset (Fin n) → M.carrier) →ₗ[k] Finset (Fin n) → M.carrier where
  toFun f J := ∑ i ∈ J, koszulSign J i • M.commutatorVar i (f (J.erase i))
  map_add' f g := by
    ext J
    simp [Finset.sum_add_distrib]
  map_smul' c f := by
    ext J
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ c _

lemma koszulBoundary_apply (f : Finset (Fin n) → M.carrier) (I : Finset (Fin n)) :
    M.koszulBoundary f I = ∑ i ∈ Iᶜ, koszulSign I i • M.commutatorVar i (f (insert i I)) :=
  rfl

lemma koszulCoboundary_apply (f : Finset (Fin n) → M.carrier) (J : Finset (Fin n)) :
    M.koszulCoboundary f J = ∑ i ∈ J, koszulSign J i • M.commutatorVar i (f (J.erase i)) :=
  rfl

lemma koszulBoundary_koszulBoundary (f : Finset (Fin n) → M.carrier) :
    M.koszulBoundary (M.koszulBoundary f) = 0 := by
  ext I
  simp only [koszulBoundary_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul,
    Finset.sum_sigma', Pi.zero_apply]
  refine Finset.sum_involution (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hp
    rw [commutatorVar_comm, Finset.insert_comm b a,
      koszulSign_anticomm hp.1 hp.2.2 (Ne.symm hp.2.1), neg_smul, neg_add_cancel]
  · rintro ⟨a, b⟩ hp _ h
    simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hp
    exact hp.2.1 (congrArg Sigma.fst h)
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hp ⊢
    exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩

lemma koszulCoboundary_koszulCoboundary (f : Finset (Fin n) → M.carrier) :
    M.koszulCoboundary (M.koszulCoboundary f) = 0 := by
  ext J
  simp only [koszulCoboundary_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul,
    Finset.sum_sigma', Pi.zero_apply]
  refine Finset.sum_involution (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    obtain ⟨I, ha, hb, rfl⟩ : ∃ I, a ∉ I ∧ b ∉ I ∧ J = insert a (insert b I) :=
      ⟨(J.erase a).erase b, by simp, by simp, by
        rw [Finset.insert_erase (Finset.mem_erase.2 hp.2), Finset.insert_erase hp.1]⟩
    have hne : a ≠ b := Ne.symm hp.2.1
    have e₁ : (insert a (insert b I)).erase a = insert b I :=
      Finset.erase_insert (by simp [hne, ha])
    have e₂ : (insert a (insert b I)).erase b = insert a I := by
      rw [Finset.insert_comm, Finset.erase_insert (by simp [hne.symm, hb])]
    simp only [e₁, e₂, Finset.erase_insert ha, Finset.erase_insert hb, commutatorVar_comm _ b a]
    rw [← add_smul]
    suffices h : koszulSign (insert a (insert b I)) a * koszulSign (insert b I) b +
        koszulSign (insert a (insert b I)) b * koszulSign (insert a I) a = 0 by
      rw [h, zero_smul]
    rw [koszulSign_insert_of_not_lt (lt_irrefl a), koszulSign_insert_of_not_lt (lt_irrefl b),
      Finset.insert_comm a b I, koszulSign_insert_of_not_lt (lt_irrefl b),
      koszulSign_insert_of_not_lt (lt_irrefl a)]
    linear_combination koszulSign_anticomm ha hb hne
  · rintro ⟨a, b⟩ hp _ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    exact hp.2.1 (congrArg Sigma.fst h)
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
    exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩

/-- Chains of Hochschild degree `j` and internal degree `d`: functions on the subsets of the
variables with values in `M` in degree `d - 2j` on the subsets of size `j`, and `0` elsewhere;
so `0` unless `0 ≤ j ≤ n`. -/
def koszulChains (d j : ℤ) : Submodule k (Finset (Fin n) → M.carrier) :=
  Submodule.pi Set.univ fun I ↦ if (I.card : ℤ) = j then M.grading (d - 2 * j) else ⊥

/-- Cochains of Hochschild degree `j` and internal degree `d`: functions on the subsets of the
variables with values in `M` in degree `d + 2j` on the subsets of size `j`, and `0`
elsewhere; so `0` unless `0 ≤ j ≤ n`. -/
def koszulCochains (d j : ℤ) : Submodule k (Finset (Fin n) → M.carrier) :=
  Submodule.pi Set.univ fun I ↦ if (I.card : ℤ) = j then M.grading (d + 2 * j) else ⊥

lemma koszulBoundary_mem (d j : ℤ) {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.koszulChains d (j + 1)) : M.koszulBoundary f ∈ M.koszulChains d j := by
  intro I _
  dsimp only
  refine Submodule.sum_mem _ fun i hi ↦ zsmul_mem ?_ _
  have h := hf (insert i I) trivial
  simp only [Finset.card_insert_of_notMem (Finset.mem_compl.1 hi)] at h
  push_cast at h
  by_cases hI : (I.card : ℤ) = j
  · rw [if_pos (by rw [hI])] at h
    rw [if_pos hI, show d - 2 * j = d - 2 * (j + 1) + 2 by ring]
    exact M.commutatorVar_mem i h
  · rw [if_neg (by omega), SetLike.mem_coe, Submodule.mem_bot] at h
    rw [h, map_zero]
    exact Submodule.zero_mem _

lemma koszulCoboundary_mem (d j : ℤ) {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.koszulCochains d j) : M.koszulCoboundary f ∈ M.koszulCochains d (j + 1) := by
  intro J _
  dsimp only
  refine Submodule.sum_mem _ fun i hi ↦ zsmul_mem ?_ _
  have h := hf (J.erase i) trivial
  simp only [Finset.card_erase_of_mem hi] at h
  have hpos : 0 < J.card := Finset.card_pos.2 ⟨i, hi⟩
  push_cast [Nat.cast_sub hpos] at h
  by_cases hJ : (J.card : ℤ) = j + 1
  · rw [if_pos (by omega)] at h
    rw [if_pos hJ, show d + 2 * (j + 1) = d + 2 * j + 2 by ring]
    exact M.commutatorVar_mem i h
  · rw [if_neg (by omega), SetLike.mem_coe, Submodule.mem_bot] at h
    rw [h, map_zero]
    exact Submodule.zero_mem _

/-- The Koszul complex computing Hochschild homology in internal degree `d`, indexed by all
integers with zero outside `0, …, n`.  The symbol of a subset of size `j` has internal degree
`2j`, so the differential keeps the internal degree. -/
def hochschildChainComplex (d : ℤ) : ChainComplex (ModuleCat.{u} k) ℤ :=
  ChainComplex.of (fun j ↦ ModuleCat.of k (M.koszulChains d j))
    (fun j ↦ ModuleCat.ofHom (M.koszulBoundary.restrict fun _ ↦ M.koszulBoundary_mem d j))
    (fun j ↦ by ext f I; exact congrFun (M.koszulBoundary_koszulBoundary f.1) I)

/-- The Koszul complex computing Hochschild cohomology in internal degree `d`, indexed by all
integers with zero outside `0, …, n`.  The dual symbol of a subset of size `j` has internal
degree `-2j`, so the differential keeps the internal degree. -/
def hochschildCochainComplex (d : ℤ) : CochainComplex (ModuleCat.{u} k) ℤ :=
  CochainComplex.of (fun j ↦ ModuleCat.of k (M.koszulCochains d j))
    (fun j ↦ ModuleCat.ofHom (M.koszulCoboundary.restrict fun _ ↦ M.koszulCoboundary_mem d j))
    (fun j ↦ by ext f I; exact congrFun (M.koszulCoboundary_koszulCoboundary f.1) I)

variable {M} {N : GradedBimodule k n}

/-- A map of bimodules applied to the values of chains. -/
def koszulMap (f : M ⟶ N) :
    (Finset (Fin n) → M.carrier) →ₗ[k] Finset (Fin n) → N.carrier :=
  LinearMap.funLeft k N.carrier id ∘ₗ
    LinearMap.pi fun I ↦ (f.toLinearMap.restrictScalars k) ∘ₗ LinearMap.proj I

lemma koszulMap_apply (f : M ⟶ N) (c : Finset (Fin n) → M.carrier) (I : Finset (Fin n)) :
    koszulMap f c I = f.toLinearMap (c I) :=
  rfl

lemma commutatorVar_map (f : M ⟶ N) (i : Fin n) (x : M.carrier) :
    N.commutatorVar i (f.toLinearMap x) = f.toLinearMap (M.commutatorVar i x) :=
  (f.toLinearMap.map_smul _ x).symm

lemma koszulBoundary_map (f : M ⟶ N) (c : Finset (Fin n) → M.carrier) :
    N.koszulBoundary (koszulMap f c) = koszulMap f (M.koszulBoundary c) := by
  ext I
  simp only [koszulBoundary_apply, koszulMap_apply, map_sum, map_zsmul, commutatorVar_map]

lemma koszulCoboundary_map (f : M ⟶ N) (c : Finset (Fin n) → M.carrier) :
    N.koszulCoboundary (koszulMap f c) = koszulMap f (M.koszulCoboundary c) := by
  ext I
  simp only [koszulCoboundary_apply, koszulMap_apply, map_sum, map_zsmul, commutatorVar_map]

lemma koszulMap_mem_chains (f : M ⟶ N) (d j : ℤ) {c : Finset (Fin n) → M.carrier}
    (hc : c ∈ M.koszulChains d j) : koszulMap f c ∈ N.koszulChains d j := by
  intro I _
  have h := hc I trivial
  dsimp only at h ⊢
  split_ifs at h ⊢
  · exact f.map_mem h
  · simp only [SetLike.mem_coe, Submodule.mem_bot] at h ⊢
    rw [koszulMap_apply, h, map_zero]

lemma koszulMap_mem_cochains (f : M ⟶ N) (d j : ℤ) {c : Finset (Fin n) → M.carrier}
    (hc : c ∈ M.koszulCochains d j) : koszulMap f c ∈ N.koszulCochains d j := by
  intro I _
  have h := hc I trivial
  dsimp only at h ⊢
  split_ifs at h ⊢
  · exact f.map_mem h
  · simp only [SetLike.mem_coe, Submodule.mem_bot] at h ⊢
    rw [koszulMap_apply, h, map_zero]

end GradedBimodule

open GradedBimodule

variable (k n)

/-- The Koszul complex for Hochschild homology as a functor. -/
def hochschildChainFunctor (d : ℤ) :
    GradedBimodule k n ⥤ ChainComplex (ModuleCat.{u} k) ℤ where
  obj M := M.hochschildChainComplex d
  map {M N} f :=
    ChainComplex.ofHom
      (fun j ↦ ModuleCat.ofHom ((koszulMap f).restrict fun _ ↦ koszulMap_mem_chains f d j))
      (fun j ↦ by
        simp only [hochschildChainComplex, ChainComplex.of_d]
        ext c I
        exact congrFun (koszulBoundary_map f c.1) I)

/-- The Koszul complex for Hochschild cohomology as a functor. -/
def hochschildCochainFunctor (d : ℤ) :
    GradedBimodule k n ⥤ CochainComplex (ModuleCat.{u} k) ℤ where
  obj M := M.hochschildCochainComplex d
  map {M N} f :=
    CochainComplex.ofHom
      (fun j ↦ ModuleCat.ofHom ((koszulMap f).restrict fun _ ↦ koszulMap_mem_cochains f d j))
      (fun j ↦ by
        simp only [hochschildCochainComplex, CochainComplex.of_d]
        ext c I
        exact congrFun (koszulCoboundary_map f c.1) I)

instance (d : ℤ) : (hochschildChainFunctor k n d).Additive where
  map_add {M N f g} := by
    refine HomologicalComplex.hom_ext _ _ fun j ↦ ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
    exact Subtype.ext (funext fun I ↦ rfl)

instance (d : ℤ) : (hochschildCochainFunctor k n d).Additive where
  map_add {M N f g} := by
    refine HomologicalComplex.hom_ext _ _ fun j ↦ ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
    exact Subtype.ext (funext fun I ↦ rfl)

/-- Hochschild homology `HH_j(R, M)` of a graded bimodule in internal degree `d`, as an additive
functor of `M`, defined as the homology of the Koszul complex in place of `Tor_j^{R⊗R}(R, M)`.


-/
def hochschildHomology (j : ℕ) (d : ℤ) : GradedBimodule k n ⥤ ModuleCat.{u} k :=
  hochschildChainFunctor k n d ⋙ HomologicalComplex.homologyFunctor _ _ (j : ℤ)

/-- Hochschild cohomology `HH^j(R, M)` of a graded bimodule in internal degree `d`, as an additive
functor of `M`, defined as the cohomology of the Koszul complex in place of `Ext^j_{R⊗R}(R, M)`.


-/
def hochschildCohomology (j : ℕ) (d : ℤ) : GradedBimodule k n ⥤ ModuleCat.{u} k :=
  hochschildCochainFunctor k n d ⋙ HomologicalComplex.homologyFunctor _ _ (j : ℤ)

instance (j : ℕ) (d : ℤ) : (hochschildHomology k n j d).Additive := by
  rw [hochschildHomology]; infer_instance

instance (j : ℕ) (d : ℤ) : (hochschildCohomology k n j d).Additive := by
  rw [hochschildCohomology]; infer_instance

end Canon.LinkHomology
