import Canon.Quantum.Lattice.OnSite
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Tests for regions and on-site actions

* Products of one operator at each site multiply and take adjoints site by site, include in larger
  volumes by identities, and a scalar at each of two sites gives the square of the scalar.
* Algebras of regions: monotone, contain their volumes, are everything for all sites and scalars
  for none; those of disjoint regions commute; the half chain misses the observables of site `0`.
* On-site actions: exist and are unique on every set of sites, multiplicative, fix the other sites
  and preserve every region; the action of a chain is the composite of those of its two halves; on
  the qubit chain the flip at site `0` is one and negates `σ^z` there, and the flip on infinitely
  many sites is not inner.
* The matrix units of a volume are products of one-site units and multiply by the delta rule; a
  product of `σ^z` reads the parity of a configuration and commutes with a product of `σ^x`
  sharing an even number of its sites.
-/

namespace Quantum.Lattice.OnSiteSanity

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {n : ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

section product

variable {Λ : Finset V}

/-- The product of identities is the identity. -/
theorem productOp_one : productOp (fun x : Λ => (1 : Matrix (Fin (d x)) (Fin (d x)) ℂ)) = 1 := by
  rw [productOp, ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ∀ x : Λ, Fin (d x)))]
  congr 1
  ext a b
  by_cases h : a = b
  · rw [Matrix.of_apply, h, Matrix.one_apply_eq]
    exact Finset.prod_eq_one fun i _ => Matrix.one_apply_eq _
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [Matrix.of_apply, Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- Products of operators multiply site by site. -/
theorem productOp_mul (u v : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    productOp u * productOp v = productOp (fun x => u x * v x) := by
  rw [productOp, productOp, productOp, ← map_mul]
  congr 1
  ext a b
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

/-- The adjoint of a product is the product of the adjoints. -/
theorem star_productOp (u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    star (productOp u) = productOp (fun x => star (u x)) := by
  rw [productOp, productOp, ← map_star]
  congr 1
  ext a b
  simp [Matrix.star_apply, star_prod]

/-- A product of unitaries is unitary. -/
theorem productOp_mem_unitary {u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ}
    (hu : ∀ x : Λ, u x ∈ unitary (Matrix (Fin (d x)) (Fin (d x)) ℂ)) :
    productOp u ∈ unitary (VolumeOp d Λ) := by
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> rw [star_productOp, productOp_mul] <;>
    simp only [fun x => (Unitary.mem_iff.1 (hu x)).1, fun x => (Unitary.mem_iff.1 (hu x)).2,
      productOp_one]

/-- In a larger volume a product is padded by identities. -/
theorem includeOp_productOp {X : Finset V} (h : X ⊆ Λ)
    (u : ∀ x : V, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    includeOp h (productOp fun x : X => u x) =
      productOp (fun x : Λ => if (x : V) ∈ X then u x else 1) := by
  rw [includeOp, localOpOn, productOp, productOp, StarAlgEquiv.symm_apply_apply]
  congr 1
  ext a b
  simp only [Matrix.of_apply]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : Λ => (x : V) ∈ X)
    (fun x : Λ => (if (x : V) ∈ X then u x else 1) (a x) (b x))]
  rw [Finset.prod_congr rfl (s₂ := Finset.univ.filter fun x : Λ => ¬ (x : V) ∈ X)
    (g := fun x : Λ => if a x = b x then 1 else 0) fun x hx => by
      rw [if_neg (Finset.mem_filter.1 hx).2, Matrix.one_apply]]
  split_ifs with hc
  · rw [Finset.prod_eq_one (s := Finset.univ.filter fun x : Λ => ¬ (x : V) ∈ X)
      (fun x hx => if_pos (hc x (by simpa using hx))), mul_one]
    refine Finset.prod_bij (fun x _ => (⟨x.1, h x.2⟩ : Λ)) (fun x _ => by simp)
      (fun x _ y _ e => Subtype.ext (Subtype.mk.inj e))
      (fun x hx => ⟨⟨x, (Finset.mem_filter.1 hx).2⟩, Finset.mem_univ _, rfl⟩) fun x _ => ?_
    rw [if_pos x.2]
  · obtain ⟨i, hi, hne⟩ : ∃ i : Λ, i ∉ ({i | (i : V) ∈ X} : Finset Λ) ∧ a i ≠ b i := by
      simpa using hc
    rw [Finset.prod_eq_zero (s := Finset.univ.filter fun x : Λ => ¬ (x : V) ∈ X)
      (i := i) (by simpa using hi) (if_neg hne), mul_zero]

/-- The scalar `2` at each of two sites gives `4`. -/
theorem productOp_two :
    productOp (d := fun _ : ℤ => 2) (fun _ : ({0, 1} : Finset ℤ) => (2 : ℂ) • 1) =
      (4 : ℂ) • 1 := by
  rw [← productOp_one, productOp, productOp, ← map_smul]
  congr 1
  ext a b
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  norm_num

/-- Scalars at the sites multiply to one scalar. -/
theorem productOp_smul (c : Λ → ℂ) (u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    productOp (fun x => c x • u x) = (∏ x, c x) • productOp u := by
  rw [productOp, productOp, ← map_smul]
  congr 1
  ext a b
  simp [Finset.prod_mul_distrib]

/-- The product of one-site matrix units is a matrix unit of the volume. -/
theorem productOp_single (I J : ∀ x : Λ, Fin (d x)) :
    productOp (fun x => Matrix.single (I x) (J x) 1) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single I J 1) := by
  rw [productOp]
  congr 1
  ext a b
  simp only [Matrix.of_apply, Matrix.single_apply]
  by_cases h : I = a ∧ J = b
  · simp [h.1, h.2]
  · rw [if_neg h]
    obtain ⟨x, hx⟩ : ∃ x, ¬(I x = a x ∧ J x = b x) := by
      by_contra hh
      exact h ⟨funext fun x => (not_not.1 (not_exists.1 hh x)).1,
        funext fun x => (not_not.1 (not_exists.1 hh x)).2⟩
    exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)

/-- The matrix units of a volume multiply by the delta rule. -/
theorem productOp_single_mul (I J K L : ∀ x : Λ, Fin (d x)) :
    productOp (fun x => Matrix.single (I x) (J x) 1) *
        productOp (fun x => Matrix.single (K x) (L x) 1) =
      if J = K then productOp (fun x => Matrix.single (I x) (L x) 1) else 0 := by
  simp only [productOp_single, ← map_mul]
  split_ifs with h
  · subst h
    simp
  · simp [Matrix.single_mul_single_of_ne _ _ _ _ h]

/-- A product of `σ^z` multiplies a basis configuration by the sign of its parity. -/
theorem productOp_z_basis {W : Type*} [DecidableEq W] {Λ : Finset W} (a : Λ → Fin 2) :
    productOp (d := fun _ : W => 2) (fun _ : Λ => !![1, 0; 0, -1]) (EuclideanSpace.single a 1) =
      (-1 : ℂ) ^ (∑ x, (a x : ℕ)) • EuclideanSpace.single a 1 := by
  have hd : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal fun i : Fin 2 => (-1 : ℂ) ^ (i : ℕ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [productOp, hd]
  ext b
  by_cases h : b = a
  · subst h
    simp [Finset.prod_pow_eq_pow_sum]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    have h0 : ∏ y, (Matrix.diagonal fun i : Fin 2 => ((-1 : ℂ)) ^ (i : ℕ)) (b y) (a y) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (Matrix.diagonal_apply_ne _ hx)
    simp only [Finset.univ_eq_attach] at h0
    simp [h0, h]

/-- A product of `σ^z` over `S` and one of `σ^x` over `T` commute when they share an even number
of sites. -/
theorem productOp_check_commute {W : Type*} [DecidableEq W] {Λ : Finset W} (S T : Finset Λ)
    (h : Even (S ∩ T).card) :
    Commute
      (productOp (d := fun _ : W => 2) fun x : Λ => if x ∈ S then !![1, 0; 0, -1] else 1)
      (productOp (d := fun _ : W => 2) fun x : Λ => if x ∈ T then !![0, 1; 1, 0] else 1) := by
  have hc : ∏ x : Λ, (if x ∈ S ∩ T then (-1 : ℂ) else 1) = 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, h.neg_one_pow]
  rw [Commute, SemiconjBy, productOp_mul, productOp_mul]
  refine Eq.trans ?_ (one_smul ℂ _)
  rw [← hc, ← productOp_smul]
  refine congrArg productOp (funext fun x => ?_)
  by_cases hS : x ∈ S <;> by_cases hT : x ∈ T <;> simp [hS, hT]

end product

section region

variable (hι : IsQuasiLocalAlgebra d ι)

/-- A volume inside a region lies in its algebra. -/
theorem apply_mem_regionAlgebra {Γ : Set V} {X : Finset V} (h : (X : Set V) ⊆ Γ)
    (a : VolumeOp d X) : ι X a ∈ hι.regionAlgebra Γ :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _
    (Set.mem_iUnion₂.2 ⟨X, h, a, rfl⟩))

/-- A closed star subalgebra containing the volumes of a region contains its algebra. -/
theorem regionAlgebra_le {Γ : Set V} {S : StarSubalgebra ℂ A} (hS : IsClosed (S : Set A))
    (h : ∀ X : Finset V, (X : Set V) ⊆ Γ → ∀ a, ι X a ∈ S) : hι.regionAlgebra Γ ≤ S :=
  StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le
    (Set.iUnion₂_subset fun X hX => Set.range_subset_iff.2 (h X hX))) hS

/-- The algebra grows with the region. -/
theorem regionAlgebra_mono {Γ Γ' : Set V} (h : Γ ⊆ Γ') :
    hι.regionAlgebra Γ ≤ hι.regionAlgebra Γ' :=
  regionAlgebra_le hι (StarSubalgebra.isClosed_topologicalClosure _)
    fun _ hX a => apply_mem_regionAlgebra hι (hX.trans h) a

/-- The algebra of all sites is everything. -/
theorem regionAlgebra_univ : hι.regionAlgebra Set.univ = ⊤ := by
  refine top_unique fun a _ => ?_
  refine (StarSubalgebra.isClosed_topologicalClosure _).closure_subset_iff.2 ?_ (hι.dense a)
  exact Set.iUnion_subset fun X => Set.range_subset_iff.2
    fun x => apply_mem_regionAlgebra hι (Set.subset_univ _) x

/-- The algebra of no sites is the scalars. -/
theorem regionAlgebra_empty (x : A) (hx : x ∈ hι.regionAlgebra ∅) :
    ∃ z : ℂ, x = algebraMap ℂ A z := by
  have : hι.regionAlgebra ∅ ≤ ⊥ := by
    refine regionAlgebra_le hι ?_ fun X hX a => ?_
    · have := Submodule.closed_of_finiteDimensional (LinearMap.range (Algebra.linearMap ℂ A))
      rw [LinearMap.coe_range, Algebra.coe_linearMap] at this
      rwa [StarSubalgebra.coe_bot]
    · obtain rfl : X = ∅ := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hX)
      refine StarSubalgebra.mem_bot.2
        ⟨(Matrix.toEuclideanCLM (𝕜 := ℂ)).symm a default default, ?_⟩
      rw [← AlgHomClass.commutes (ι ∅)]
      congr 1
      refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
      rw [AlgHomClass.commutes]
      ext u v
      rw [Subsingleton.elim u v, Subsingleton.elim v default]
      simp [Algebra.algebraMap_eq_smul_one]
  obtain ⟨z, hz⟩ := StarSubalgebra.mem_bot.1 (this hx)
  exact ⟨z, hz.symm⟩

/-- The algebras of disjoint regions commute. -/
theorem regionAlgebra_commute {Γ Γ' : Set V} (h : Disjoint Γ Γ') {a b : A}
    (ha : a ∈ hι.regionAlgebra Γ) (hb : b ∈ hι.regionAlgebra Γ') : Commute a b := by
  have hc : ∀ s : Set A, IsClosed ((StarSubalgebra.centralizer ℂ s : StarSubalgebra ℂ A) : Set A) :=
    fun s => by rw [StarSubalgebra.coe_centralizer]; exact Set.isClosed_centralizer _
  have h1 : hι.regionAlgebra Γ ≤ StarSubalgebra.centralizer ℂ
      (⋃ (X : Finset V) (_ : (X : Set V) ⊆ Γ'), Set.range (ι X)) := by
    refine regionAlgebra_le hι (hc _) fun X hX a => ?_
    rw [StarSubalgebra.mem_centralizer_iff]
    intro y hy
    simp only [Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨Y, hY, c, rfl⟩ := hy
    have hd : Disjoint Y X := Finset.disjoint_coe.1 (h.symm.mono hY hX)
    exact ⟨hι.commute_apply hd c a, by rw [← map_star]; exact hι.commute_apply hd (star c) a⟩
  have h2 : hι.regionAlgebra Γ' ≤ StarSubalgebra.centralizer ℂ {a} := by
    refine regionAlgebra_le hι (hc _) fun Y hY c => ?_
    have := h1 ha
    rw [StarSubalgebra.mem_centralizer_iff] at this
    rw [StarSubalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff.1 hg]
    obtain ⟨e1, e2⟩ := this (ι Y c) (Set.mem_iUnion₂.2 ⟨Y, hY, c, rfl⟩)
    refine ⟨e1.symm, ?_⟩
    have := congrArg star e2
    rw [star_mul, star_mul, star_star] at this
    exact this
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 (h2 hb) a rfl).1

/-- The operator of one site given by a matrix. -/
noncomputable def one1 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    VolumeOp (fun _ : ℤ => 2) ({0} : Finset ℤ) :=
  productOp (d := fun _ : ℤ => 2) (fun _ : ({0} : Finset ℤ) => M)

/-- The one-site operator has the entries of its matrix. -/
theorem one1_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (one1 M) (fun _ => i) (fun _ => j) = M i j := by
  rw [one1, productOp, StarAlgEquiv.symm_apply_apply]
  simp

/-- The left half chain misses the flip of site `0`. -/
theorem flip_notMem_left {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ι {0} (one1 !![0, 1; 1, 0]) ∉ hι.regionAlgebra (Set.Iio 0) := fun h => by
  have h0 : ι {0} (one1 !![1, 0; 0, -1]) ∈ hι.regionAlgebra {0} :=
    apply_mem_regionAlgebra hι (by simp) _
  have := hι.injective {0} ((map_mul (ι {0}) _ _).trans ((regionAlgebra_commute hι
    (by simp) h h0).eq.trans (map_mul (ι {0}) _ _).symm))
  rw [one1, one1, productOp_mul, productOp_mul, ← one1, ← one1] at this
  have e := one1_apply (!![0, 1; 1, 0] * !![1, 0; 0, -1]) 0 1
  rw [this, one1_apply] at e
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at e

end region

section action

variable {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {G : Type*} [Group G]
  {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {Γ : Set V} {β : G → A ≃⋆ₐ[ℂ] A}

/-- An automorphism of a C*-algebra is continuous. -/
theorem continuous_aut (e : A ≃⋆ₐ[ℂ] A) : Continuous e :=
  (StarAlgEquiv.isometry e).continuous

/-- There is at most one action. -/
theorem action_unique (hβ : hι.IsOnSiteAction U Γ β) {γ : G → A ≃⋆ₐ[ℂ] A}
    (hγ : hι.IsOnSiteAction U Γ γ) : β = γ := by
  refine funext fun g => StarAlgEquiv.ext fun a => ?_
  refine congrFun (Continuous.ext_on hι.dense (continuous_aut _) (continuous_aut _) ?_) a
  rintro _ hb
  simp only [Set.mem_iUnion, Set.mem_range] at hb
  obtain ⟨X, x, rfl⟩ := hb
  rw [hβ, hγ]

/-- The action is multiplicative. -/
theorem action_mul (hβ : hι.IsOnSiteAction U Γ β) (g h : G) (a : A) :
    β (g * h) a = β g (β h a) := by
  classical
  refine congrFun (Continuous.ext_on (g := fun a => β g (β h a)) hι.dense (continuous_aut _)
    ((continuous_aut _).comp (continuous_aut _)) ?_) a
  rintro _ hb
  simp only [Set.mem_iUnion, Set.mem_range] at hb
  obtain ⟨X, x, rfl⟩ := hb
  simp only [hβ _ X _]
  have : productOp (d := fun _ => n) (fun x : X =>
      if (x : V) ∈ Γ then (U g : Matrix (Fin n) (Fin n) ℂ) else 1) *
    productOp (d := fun _ => n) (fun x : X =>
      if (x : V) ∈ Γ then (U h : Matrix (Fin n) (Fin n) ℂ) else 1) =
    productOp (d := fun _ => n) (fun x : X =>
      if (x : V) ∈ Γ then (U (g * h) : Matrix (Fin n) (Fin n) ℂ) else 1) := by
    rw [productOp_mul]
    congr 1
    funext x
    split_ifs <;> simp
  rw [← this, star_mul]
  simp only [mul_assoc]

/-- The action fixes the other sites. -/
theorem action_fix (hβ : hι.IsOnSiteAction U Γ β) {X : Finset V} (hX : ∀ x ∈ X, x ∉ Γ) (g : G)
    (a : VolumeOp (fun _ => n) X) : β g (ι X a) = ι X a := by
  classical
  rw [hβ]
  have : productOp (d := fun _ => n) (fun x : X =>
      if (x : V) ∈ Γ then (U g : Matrix (Fin n) (Fin n) ℂ) else 1) = 1 := by
    refine Eq.trans (congrArg productOp (funext fun x => if_neg (hX x x.2))) productOp_one
  rw [this]
  simp

/-- The action preserves the algebra of every region. -/
theorem action_mapsTo (hβ : hι.IsOnSiteAction U Γ β) (g : G) (Δ : Set V) :
    Set.MapsTo (β g) (hι.regionAlgebra Δ : Set A) (hι.regionAlgebra Δ) := by
  intro a ha
  have : hι.regionAlgebra Δ ≤ (hι.regionAlgebra Δ).comap (β g).toStarAlgHom := by
    refine regionAlgebra_le hι ?_ fun X hX x => ?_
    · exact (StarSubalgebra.isClosed_topologicalClosure _).preimage (continuous_aut (β g))
    · change β g (ι X x) ∈ hι.regionAlgebra Δ
      rw [hβ]
      exact apply_mem_regionAlgebra hι hX _
  exact this ha

/-- The trivial representation acts trivially. -/
theorem action_trivial : hι.IsOnSiteAction (1 : G →* Matrix.unitaryGroup (Fin n) ℂ) Γ
    (fun _ => StarAlgEquiv.refl ℂ A) := by
  classical
  intro g X a
  have : productOp (d := fun _ => n) (fun x : X => if (x : V) ∈ Γ then
      (((1 : G →* Matrix.unitaryGroup (Fin n) ℂ) g) : Matrix (Fin n) (Fin n) ℂ) else 1) = 1 := by
    simp only [MonoidHom.one_apply, OneMemClass.coe_one, ite_self]
    exact productOp_one
  rw [this]
  simp

/-- The product over a finite set, in a volume containing it and `X`, is the product over the
sites of `X` times one over the other sites. -/
theorem productOp_split (F X : Finset V) (M : Matrix (Fin n) (Fin n) ℂ) :
    includeOp (Finset.subset_union_right (s₁ := X) (s₂ := F))
        (productOp (d := fun _ => n) fun _ : F => M) =
      includeOp (Finset.subset_union_left (s₁ := X) (s₂ := F))
          (productOp (d := fun _ => n) fun x : X => if (x : V) ∈ (F : Set V) then M else 1) *
        includeOp (Finset.sdiff_subset (s := X ∪ F) (t := X))
          (productOp (d := fun _ => n) fun x : ((X ∪ F) \ X : Finset V) =>
            if (x : V) ∈ F then M else 1) := by
  rw [includeOp_productOp _ (fun _ => M),
    includeOp_productOp _ (fun x => if x ∈ (F : Set V) then M else 1),
    includeOp_productOp _ (fun x => if x ∈ F then M else 1), productOp_mul]
  refine congrArg productOp (funext fun x => ?_)
  have hx := x.2
  simp only [Finset.mem_coe, Finset.mem_sdiff, hx, true_and]
  split_ifs <;> simp

/-- A unitary factor commuting with the middle element drops out of a conjugation. -/
theorem conj_drop {R : Type*} [Monoid R] [StarMul R] {p r b : R} (h : Commute r b)
    (hr : r * star r = 1) : p * r * b * star (p * r) = p * b * star p := by
  rw [star_mul, mul_assoc p r b, h.eq, ← mul_assoc p b r, mul_assoc (p * b) r,
    ← mul_assoc r (star r), hr, one_mul]

/-- Conjugation by a product over a finite set is, on every volume, conjugation by its factors
there. -/
theorem conj_finite (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (F X : Finset V)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (a : VolumeOp (fun _ => n) X) :
    ι F (productOp fun _ => M) * ι X a * star (ι F (productOp fun _ => M)) =
      ι X (productOp (fun x : X => if (x : V) ∈ (F : Set V) then M else 1) * a *
        star (productOp fun x : X => if (x : V) ∈ (F : Set V) then M else 1)) := by
  have hS := congrArg (ι (X ∪ F)) (productOp_split F X M)
  rw [map_mul, hι.apply_includeOp, hι.apply_includeOp, hι.apply_includeOp] at hS
  rw [map_mul, map_mul, map_star, hS]
  refine conj_drop (hι.commute_apply Finset.sdiff_disjoint _ a) ?_
  rw [← map_star, ← map_mul, star_productOp, productOp_mul]
  refine (congrArg (ι _) ((congrArg productOp (funext fun x => ?_)).trans productOp_one)).trans
    (map_one _)
  split_ifs
  · exact (Unitary.mem_iff.1 hM).2
  · simp

/-- On the sites of a finite set the action is conjugation by an element of that volume. -/
theorem exists_action_finite (F : Finset V) (U : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hι : IsQuasiLocalAlgebra (fun _ => n) ι) :
    ∃ β, hι.IsOnSiteAction U F β ∧
      ∀ g a, β g a = ι F (productOp fun _ => (U g : Matrix (Fin n) (Fin n) ℂ)) * a *
        star (ι F (productOp fun _ => (U g : Matrix (Fin n) (Fin n) ℂ))) := by
  let u : G → unitary A := fun g => ⟨ι F (productOp fun _ => (U g : Matrix (Fin n) (Fin n) ℂ)),
    Unitary.map_mem (ι F) (productOp_mem_unitary fun _ => (U g).2)⟩
  refine ⟨fun g => Unitary.conjStarAlgAut ℂ A (u g), fun g X a => ?_, fun g a => rfl⟩
  refine (conj_finite hι F X (U g).2 a).trans ?_
  congr!

/-- On the qubit chain the flip of site `0` is an on-site action that negates `σ^z` there. -/
theorem exists_flip {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (U : ℤˣ →* Matrix.unitaryGroup (Fin 2) ℂ)
    (hU : (U (-1) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0]) :
    ∃ β, hι.IsOnSiteAction U ({0} : Finset ℤ) β ∧
      β (-1) (ι {0} (one1 !![1, 0; 0, -1])) = - ι {0} (one1 !![1, 0; 0, -1]) := by
  obtain ⟨β, hβ, hb⟩ := exists_action_finite {0} U hι
  refine ⟨β, hβ, ?_⟩
  rw [hb, hU, ← one1, ← map_star, ← map_mul, ← map_mul, ← map_neg]
  congr 1
  rw [one1, one1, star_productOp, productOp_mul, productOp_mul]
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.ext fun a b => ?_)
  rw [map_neg, productOp, productOp, StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply]
  simp
  generalize a default = i
  generalize b default = j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.vecMul, dotProduct]

/-- The identity is not the action of the flip at site `0` of the qubit chain. -/
theorem not_action_refl {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (U : ℤˣ →* Matrix.unitaryGroup (Fin 2) ℂ)
    (hU : (U (-1) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0]) :
    ¬ hι.IsOnSiteAction U ({0} : Finset ℤ) fun _ => StarAlgEquiv.refl ℂ A := by
  intro h
  obtain ⟨β, hβ, hb⟩ := exists_flip hι U hU
  rw [action_unique hβ h] at hb
  have h2 : (2 : ℂ) • ι {0} (one1 !![(1 : ℂ), 0; 0, -1]) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 hb
  rw [← map_smul, map_eq_zero_iff _ (hι.injective _)] at h2
  have h3 := congrFun (congrFun (congrArg
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ({0} : Finset ℤ) → Fin 2)).symm h2) fun _ => 0) fun _ => 0
  rw [one1, productOp, map_smul, StarAlgEquiv.symm_apply_apply, map_zero] at h3
  simp at h3

/-- Every representation acts on every set of sites. -/
theorem exists_action (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (U : G →* Matrix.unitaryGroup (Fin n) ℂ) (Γ : Set V) :
    ∃ β, hι.IsOnSiteAction U Γ β := by
  classical
  suffices key : ∀ g, ∃ e : A ≃⋆ₐ[ℂ] A, ∀ X a, e (ι X a) =
      ι X (productOp (fun x : X => if (x : V) ∈ Γ then (U g : Matrix (Fin n) (Fin n) ℂ) else 1) *
        a * star (productOp fun x : X =>
          if (x : V) ∈ Γ then (U g : Matrix (Fin n) (Fin n) ℂ) else 1)) by
    choose β hβ using key
    exact ⟨β, fun g X a => (hβ g X a).trans (by congr!)⟩
  intro g
  let M : Matrix (Fin n) (Fin n) ℂ := U g
  let P : ∀ X : Finset V, VolumeOp (fun _ => n) X := fun X =>
    productOp fun x : X => if (x : V) ∈ Γ then M else 1
  have hP : ∀ X, P X ∈ unitary (VolumeOp (fun _ => n) X) := fun X => by
    refine productOp_mem_unitary fun x => ?_
    split_ifs
    exacts [(U g).2, one_mem _]
  let F : Finset V → A ≃⋆ₐ[ℂ] A := fun Λ =>
    (exists_action_finite {x ∈ Λ | x ∈ Γ} U hι).choose g
  have hF : ∀ (X Λ : Finset V), X ⊆ Λ → ∀ a, F Λ (ι X a) = ι X (P X * a * star (P X)) := by
    intro X Λ h a
    rw [(exists_action_finite {x ∈ Λ | x ∈ Γ} U hι).choose_spec.1 g X a]
    congr! 5 <;> simp [M, h (Subtype.mem _)]
  have hd : ∀ Λ x y, dist (F Λ x) (F Λ y) = dist x y := fun Λ =>
    (StarAlgEquiv.isometry (F Λ)).dist_eq
  have hconv : ∀ x, ∃ y, Filter.Tendsto (fun Λ => F Λ x) Filter.atTop (nhds y) := by
    intro x
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 (hι.dense x) (ε / 2) (half_pos hε)
    obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 hz
    refine ⟨X, fun Λ hΛ => ?_⟩
    have h4 := dist_triangle4 (F Λ x) (F Λ (ι X a)) (F X (ι X a)) (F X x)
    rw [hd, hd, hF X Λ hΛ, hF X X subset_rfl, dist_self, dist_comm (ι X a)] at h4
    linarith
  choose f hf using hconv
  let e : A →⋆ₐ[ℂ] A :=
    { toFun := f
      map_one' := tendsto_nhds_unique (hf 1) (by simp)
      map_mul' := fun x y => tendsto_nhds_unique (hf (x * y))
        (by simpa using (hf x).mul (hf y))
      map_zero' := tendsto_nhds_unique (hf 0) (by simp)
      map_add' := fun x y => tendsto_nhds_unique (hf (x + y))
        (by simpa using (hf x).add (hf y))
      commutes' := fun r => tendsto_nhds_unique (hf _) (by simp [AlgHomClass.commutes])
      map_star' := fun x => tendsto_nhds_unique (hf (star x))
        (by simpa [map_star] using (hf x).star) }
  have he : Isometry e := Isometry.of_dist_eq fun x y =>
    tendsto_nhds_unique ((hf x).dist (hf y)) (by simp [hd])
  have hval : ∀ X a, e (ι X a) = ι X (P X * a * star (P X)) := fun X a =>
    tendsto_nhds_unique (hf _) (tendsto_const_nhds.congr'
      ((Filter.eventually_ge_atTop X).mono fun Λ h => (hF X Λ h a).symm))
  refine ⟨StarAlgEquiv.ofBijective e ⟨he.injective, fun y => ?_⟩, hval⟩
  refine he.isClosedEmbedding.isClosed_range.closure_subset_iff.2 ?_ (hι.dense y)
  refine Set.iUnion_subset fun X => ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨ι X (star (P X) * a * P X), ?_⟩
  rw [hval, ← mul_assoc (P X) (star (P X) * a), ← mul_assoc (P X) (star (P X)),
    (Unitary.mem_iff.1 (hP X)).2, one_mul, mul_assoc, (Unitary.mem_iff.1 (hP X)).2, mul_one]

/-- The action on a disjoint union of two sets of sites is the composite of their actions. -/
theorem action_union {Γ' : Set V} (hΓ : Disjoint Γ Γ') {γ δ : G → A ≃⋆ₐ[ℂ] A}
    (hβ : hι.IsOnSiteAction U Γ β) (hγ : hι.IsOnSiteAction U Γ' γ)
    (hδ : hι.IsOnSiteAction U (Γ ∪ Γ') δ) (g : G) (a : A) : δ g a = β g (γ g a) := by
  classical
  refine congrFun (Continuous.ext_on (g := fun a => β g (γ g a)) hι.dense (continuous_aut _)
    ((continuous_aut _).comp (continuous_aut _)) ?_) a
  rintro _ hb
  simp only [Set.mem_iUnion, Set.mem_range] at hb
  obtain ⟨X, x, rfl⟩ := hb
  simp only [hβ _ X _, hγ _ X _, hδ _ X _]
  have : productOp (d := fun _ => n) (fun x : X =>
      if (x : V) ∈ Γ ∪ Γ' then (U g : Matrix (Fin n) (Fin n) ℂ) else 1) =
    productOp (d := fun _ => n) (fun x : X =>
      if (x : V) ∈ Γ then (U g : Matrix (Fin n) (Fin n) ℂ) else 1) *
    productOp (d := fun _ => n) (fun x : X =>
      if (x : V) ∈ Γ' then (U g : Matrix (Fin n) (Fin n) ℂ) else 1) := by
    rw [productOp_mul]
    refine congrArg productOp (funext fun x => ?_)
    by_cases h : (x : V) ∈ Γ
    · simp [h, Set.disjoint_left.1 hΓ h]
    · simp [h]
  refine Eq.trans ?_ ((congrArg (fun P => ι X (P * x * star P)) this).trans
    (by rw [star_mul]; simp only [mul_assoc]))
  congr!

/-- On the chain the actions of the two halves exist and compose to the action of all sites. -/
theorem exists_action_halves {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (U : G →* Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ τ τL τR, hι.IsOnSiteAction U Set.univ τ ∧ hι.IsOnSiteAction U (Set.Iio 0) τL ∧
      hι.IsOnSiteAction U (Set.Ici 0) τR ∧ ∀ g a, τ g a = τL g (τR g a) := by
  obtain ⟨τ, hτ⟩ := exists_action hι U Set.univ
  obtain ⟨τL, hL⟩ := exists_action hι U (Set.Iio 0)
  obtain ⟨τR, hR⟩ := exists_action hι U (Set.Ici 0)
  rw [← Set.Iio_union_Ici (a := (0 : ℤ))] at hτ
  refine ⟨τ, τL, τR, ?_, hL, hR, fun g a => action_union ?_ hL hR hτ g a⟩
  · rwa [← Set.Iio_union_Ici (a := (0 : ℤ))]
  · exact Set.disjoint_left.2 fun x h h' => not_lt.2 (Set.mem_Ici.1 h') h

/-- The flip on infinitely many sites of the qubit chain is not inner. -/
theorem flip_not_inner {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    {hι : IsQuasiLocalAlgebra (fun _ => 2) ι} {U : ℤˣ →* Matrix.unitaryGroup (Fin 2) ℂ}
    (hU : (U (-1) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0]) {Γ : Set ℤ} (hΓ : Γ.Infinite)
    {β : ℤˣ → A ≃⋆ₐ[ℂ] A} (hβ : hι.IsOnSiteAction U Γ β) :
    ¬ ∃ u ∈ unitary A, ∀ a, β (-1) a = u * a * star u := by
  classical
  have : Nontrivial A := (hι.injective ∅).nontrivial
  rintro ⟨u, hu, h⟩
  obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.1 (hι.dense u) (1 / 2) one_half_pos
  obtain ⟨X, w, rfl⟩ := Set.mem_iUnion.1 hv
  obtain ⟨x, hx, hxX⟩ := hΓ.exists_notMem_finset X
  set Z := productOp (d := fun _ : ℤ => 2) (fun _ : ({x} : Finset ℤ) => !![1, 0; 0, -1])
  have hZ : Z ∈ unitary (VolumeOp (fun _ : ℤ => 2) {x}) := by
    refine productOp_mem_unitary fun _ => Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two])
  have hneg : β (-1) (ι {x} Z) = - ι {x} Z := by
    rw [hβ, ← map_neg, ← neg_one_smul ℂ Z]
    refine congrArg (ι {x}) ?_
    have hs : (∏ _ : ({x} : Finset ℤ), (-1 : ℂ)) = -1 := by simp
    rw [← hs, ← productOp_smul, star_productOp, productOp_mul, productOp_mul]
    refine congrArg productOp (funext fun y => ?_)
    rw [if_pos (by rw [Finset.mem_singleton.1 y.2]; exact hx), hU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  set z := ι {x} Z
  have hz : z ∈ unitary A := Unitary.map_mem _ hZ
  have huz : u * z = -(z * u) := by
    have := congrArg (· * u) ((h z).symm.trans hneg)
    simpa [mul_assoc, (Unitary.mem_iff.1 hu).1] using this
  have hc : Commute (ι X w) z := hι.commute_apply (Finset.disjoint_singleton_right.2 hxX) w Z
  have h2 : ‖(2 : ℂ) • (u * z)‖ < 2 := by
    have : (2 : ℂ) • (u * z) = (u - ι X w) * z - z * (u - ι X w) := by
      rw [sub_mul, mul_sub, hc.eq, two_smul]
      linear_combination (norm := abel) huz
    rw [this]
    rw [dist_eq_norm] at huv
    have := CStarRing.norm_of_mem_unitary hz
    nlinarith [norm_sub_le ((u - ι X w) * z) (z * (u - ι X w)), norm_mul_le (u - ι X w) z,
      norm_mul_le z (u - ι X w)]
  rw [norm_smul, CStarRing.norm_of_mem_unitary (mul_mem hu hz)] at h2
  norm_num at h2

end action

end Quantum.Lattice.OnSiteSanity
