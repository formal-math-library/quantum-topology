import Canon.Skein.Cluster.FockGoncharov.SeedModularGroup
import Canon.Skein.Cluster.FockGoncharov.ModularGroup.Sanity
import Mathlib.CategoryTheory.Groupoid.Discrete

/-!
# Tests for the cluster modular groupoid and the cluster modular group of a seed

The seeds `rankOne`, `rankOneFrozen` and `a2`, the transformations `cMut`, `cMutMutIso` and
`a2Loop`, and the computations of the maps which they induce on the seed tori, are those of the
tests of `Canon.Skein.Cluster.FockGoncharov.ModularGroup`.
-/

namespace ClusterEnsemble.LatticeSeed.SeedModularGroupSanity

noncomputable section

open CategoryTheory

open ClusterEnsemble.LatticeSeed.Sanity ClusterEnsemble.LatticeSeed.IsoSanity ModularGroupTerms

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-! ### The groupoid -/

/-- The cluster modular groupoid of `s` is the connected component of `s` in the groupoid
`ClusterModularGroupoid I Λ` on all the seeds. -/
theorem transformationGroupoid_eq_component (s : LatticeSeed I Λ) :
    transformationGroupoid s = ClusterModularGroupoid.Component s :=
  rfl

/-- The inclusion of the cluster modular groupoid of `s` in the groupoid on all the seeds. -/
def incl (s : LatticeSeed I Λ) : transformationGroupoid s ⥤ ClusterModularGroupoid I Λ :=
  CategoryTheory.ConnectedComponents.ι _

/-- The inclusion sends the base object to the seed `s`. -/
theorem incl_obj_base (s : LatticeSeed I Λ) : (incl s).obj (transformationGroupoid.base s) = ⟨⟨s⟩⟩ :=
  rfl

/-- Every object of the cluster modular groupoid of `s` is joined to `s` by a morphism. -/
theorem nonempty_hom_base (s : LatticeSeed I Λ) (X : transformationGroupoid s) :
    Nonempty (transformationGroupoid.base s ⟶ X) :=
  haveI : IsConnected (transformationGroupoid s) :=
    inferInstanceAs (IsConnected (CategoryTheory.ConnectedComponents.mk _).Component)
  CategoryTheory.nonempty_hom_of_preconnected_groupoid _ _

/-- Every seed reached from `s` by a seed cluster transformation is an object of the cluster
modular groupoid of `s`. -/
theorem exists_obj_of_clusterTransformation {s t : LatticeSeed I Λ}
    (c : s.ClusterTransformation t) : ∃ X : transformationGroupoid s, (incl s).obj X = ⟨⟨t⟩⟩ :=
  ⟨⟨⟨⟨t⟩⟩, Quotient.sound' (Zigzag.of_inv ((CategoryTheory.Quotient.functor _).map
    (composePath ((Quiver.FreeGroupoid.of (LatticeSeed I Λ)).mapPath c))))⟩, rfl⟩

/-- The frozen set of a rank-one seed, as a quiver map from the mutations and the seed
isomorphisms: no step changes it. -/
def frozenPrefunctor : LatticeSeed Unit (Unit → ℤ) ⥤q Discrete (Set Unit) where
  obj v := ⟨v.frozen⟩
  map {v w} e := Discrete.eqToHom (by
    cases e with
    | mutate k hk => rfl
    | iso e => exact Set.ext fun a => (e.frozen_iff a).symm.trans (by
        rw [Subsingleton.elim (e.σ a) a]))

/-- The frozen set of a rank-one seed, as a functor on the groupoid of all rank-one seeds. -/
def frozenFunctor : ClusterModularGroupoid Unit (Unit → ℤ) ⥤ Discrete (Set Unit) :=
  CategoryTheory.Quotient.lift _ (Quiver.FreeGroupoid.lift frozenPrefunctor)
    (fun _ _ _ _ _ => Subsingleton.elim _ _)

/-- The rank-one seed whose vertex is frozen is not an object of the cluster modular groupoid of
the rank-one seed: no chain of mutations and seed isomorphisms joins the two. -/
theorem not_exists_obj_rankOneFrozen :
    ¬ ∃ X : transformationGroupoid rankOne, (incl rankOne).obj X = ⟨⟨rankOneFrozen⟩⟩ := by
  rintro ⟨X, hX⟩
  have hz : Zigzag ((incl rankOne).obj X) ⟨⟨rankOne⟩⟩ := Quotient.exact' X.property
  rw [hX] at hz
  have h := eq_of_zigzag _ (zigzag_obj_of_zigzag frozenFunctor hz)
  have h' : (Set.univ : Set Unit) = ∅ := h
  exact Set.univ_nonempty.ne_empty h'

/-! ### The group -/

/-- The cluster modular group of `s` is the group `ClusterModularGroup s` of automorphisms of `s`
in the groupoid on all the seeds. -/
def toClusterModularGroup (s : LatticeSeed I Λ) : modularGroup s ≃* ClusterModularGroup s :=
  (ObjectProperty.fullyFaithfulι _).autMulEquivOfFullyFaithful (transformationGroupoid.base s)

/-- The comparison with `ClusterModularGroup s` sends the class of a seed cluster transformation
to its class. -/
theorem toClusterModularGroup_toModularGroup {s : LatticeSeed I Λ}
    (c : s.ClusterTransformation s) :
    (toClusterModularGroup s c.toModularGroup).hom = (CategoryTheory.Quotient.functor _).map
      (composePath ((Quiver.FreeGroupoid.of (LatticeSeed I Λ)).mapPath c)) :=
  rfl

/-- The class of a trivial seed cluster transformation is the unit. -/
theorem toModularGroup_eq_one {s : LatticeSeed I Λ} (c : s.ClusterTransformation s)
    (h : c.IsTrivial) : c.toModularGroup = 1 := by
  apply (toClusterModularGroup s).injective
  rw [map_one]
  exact Iso.ext ((CategoryTheory.Quotient.sound _ (TrivialHomRel.of c h)).trans
    (CategoryTheory.Functor.map_id _ _))

/-- The class of the empty transformation is the unit. -/
theorem toModularGroup_nil (s : LatticeSeed I Λ) :
    ClusterTransformation.toModularGroup (Quiver.Path.nil : s.ClusterTransformation s) = 1 := by
  apply (toClusterModularGroup s).injective
  rw [map_one]
  exact Iso.ext ((toClusterModularGroup_toModularGroup _).trans
    ((CategoryTheory.Quotient.functor TrivialHomRel).map_id _))

/-- The product is the composition: the class of `c` followed by `c'` is the product of the class
of `c'` and the class of `c`. -/
theorem toModularGroup_comp {s : LatticeSeed I Λ} (c c' : s.ClusterTransformation s) :
    ClusterTransformation.toModularGroup (c.comp c') = c'.toModularGroup * c.toModularGroup := by
  apply (toClusterModularGroup s).injective
  rw [map_mul]
  refine Iso.ext ?_
  show (CategoryTheory.Quotient.functor TrivialHomRel).map
      (composePath ((Quiver.FreeGroupoid.of (LatticeSeed I Λ)).mapPath (c.comp c'))) =
    (CategoryTheory.Quotient.functor TrivialHomRel).map
      (composePath ((Quiver.FreeGroupoid.of (LatticeSeed I Λ)).mapPath c)) ≫
    (CategoryTheory.Quotient.functor TrivialHomRel).map
      (composePath ((Quiver.FreeGroupoid.of (LatticeSeed I Λ)).mapPath c'))
  rw [Prefunctor.mapPath_comp]
  erw [CategoryTheory.composePath_comp]
  exact (CategoryTheory.Quotient.functor _).map_comp _ _

/-- The formal inverses change nothing: a mutation `μ_k`, followed by `μ_k` and by a seed
isomorphism `σ = 1` back to `s`, has class the unit, so that the inverse of the class of `μ_k` is
the class of `μ_k` followed by `σ`. -/
theorem toModularGroup_mutate_mutate_iso (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (hk' : k ∉ (s.mutate k hk).frozen) (e : ((s.mutate k hk).mutate k hk').Iso s) (he : e.σ = 1) :
    ClusterTransformation.toModularGroup
      (((Quiver.Path.nil.cons (ClusterStep.mutate k hk : s ⟶ s.mutate k hk)).cons
      (ClusterStep.mutate (s := s.mutate k hk) k hk' :
        s.mutate k hk ⟶ (s.mutate k hk).mutate k hk')).cons
      (ClusterStep.iso e : (s.mutate k hk).mutate k hk' ⟶ s) : s.ClusterTransformation s) = 1 :=
  toModularGroup_eq_one _ (isTrivial_mutate_mutate_iso s k hk hk' e he)

/-- Rank one: the mutation, followed twice and closed up by the seed isomorphism `σ = 1`, is
trivial, so its class is the unit. -/
theorem toModularGroup_cMutMutIso : cMutMutIso.toModularGroup = 1 :=
  toModularGroup_eq_one _ isTrivial_mutate_mutate

/-- Rank one: the class of the mutation closed up by the seed isomorphism `σ = 1`, which is
`X ↦ X⁻¹` on the seed `X`-torus, is not the unit. -/
theorem toModularGroup_cMut_ne_one : cMut.toModularGroup ≠ 1 := by
  intro h1
  have hg : (CategoryTheory.Quotient.functor _).map
      (composePath ((Quiver.FreeGroupoid.of (LatticeSeed Unit (Unit → ℤ))).mapPath cMut)) =
        𝟙 (⟨⟨rankOne⟩⟩ : ClusterModularGroupoid Unit (Unit → ℤ)) := by
    rw [← toClusterModularGroup_toModularGroup, h1, map_one]
    rfl
  have hs : pathSign cMut = 1 :=
    (lift_map_composePath cMut).symm.trans
      ((congrArg signFunctor.map hg).trans (signFunctor.map_id _))
  have h2 : IsUnit (1 + ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ)) :=
    isUnit_iff_ne_zero.2 (by norm_num)
  have he : (fun _ => (1 : ℤ)) = rankOne.basis () := funext fun _ => by simp
  have := (toriMap_fst_eq cMut (xPt _) (by rw [he, xPt_basis]; norm_num)).symm.trans
    (xMap_mutate_relabel _ h2)
  rw [hs, Units.val_one, one_smul, Option.some.injEq] at this
  have := congrArg (fun y : (Unit → ℤ) →+ Additive ℚˣ => ((y (rankOne.basis ())).toMul : ℚ)) this
  norm_num [xPt_basis] at this

/-- Not every seed cluster transformation from a seed to itself has class the unit. -/
theorem exists_toModularGroup_ne_one :
    ∃ (s : LatticeSeed Unit (Unit → ℤ)) (c : s.ClusterTransformation s),
      c.toModularGroup ≠ 1 :=
  ⟨rankOne, cMut, toModularGroup_cMut_ne_one⟩

/-- Rank zero: both seed tori are points and the cluster modular group is trivial. -/
theorem subsingleton_modularGroup_rankZero (s : LatticeSeed Empty (Empty → ℤ)) :
    Subsingleton (modularGroup s) :=
  haveI := rankZero_clusterModularGroup_subsingleton s
  (toClusterModularGroup s).toEquiv.subsingleton

/-- Type `A₂`: the class of the mutation at the first vertex followed by the seed isomorphism
which exchanges the two vertices has order five in the cluster modular group. -/
theorem orderOf_toModularGroup_a2Loop : orderOf a2Loop.toModularGroup = 5 := by
  rw [← (toClusterModularGroup a2).orderOf_eq, ← orderOf_a2Mu]
  rfl

/-! ### The mutation class -/

/-- The isomorphism of the cluster modular groups of `s` and of `t` given by a seed cluster
transformation `c` from `s` to `t`: the conjugation by the class of `c` in the groupoid. -/
def conjEquiv {s t : LatticeSeed I Λ} (c : s.ClusterTransformation t) :
    modularGroup s ≃* modularGroup t :=
  (toClusterModularGroup s).trans
    ((Iso.conjAut ((Groupoid.isoEquivHom _ _).symm
      ((CategoryTheory.Quotient.functor TrivialHomRel).map
        (composePath ((Quiver.FreeGroupoid.of (LatticeSeed I Λ)).mapPath c))))).trans
      (toClusterModularGroup t).symm)

/-- Up to isomorphism the cluster modular group depends only on the mutation class: the groups
of two seeds joined by a seed cluster transformation are isomorphic. -/
theorem nonempty_mulEquiv_modularGroup {s t : LatticeSeed I Λ} (c : s.ClusterTransformation t) :
    Nonempty (modularGroup s ≃* modularGroup t) :=
  ⟨conjEquiv c⟩

/-- Along a seed cluster transformation `c` from `s` to itself, the isomorphism is the inner
automorphism of the class of `c`. -/
theorem conjEquiv_apply_self {s : LatticeSeed I Λ} (c : s.ClusterTransformation s)
    (g : modularGroup s) :
    conjEquiv c g = c.toModularGroup * g * c.toModularGroup⁻¹ := by
  apply (toClusterModularGroup s).injective
  rw [map_mul, map_mul, map_inv]
  refine ((toClusterModularGroup s).apply_symm_apply _).trans ((Iso.conjAut_apply _ _).trans ?_)
  rfl

/-! ### The multipliers -/

omit [DecidableEq I] in
/-- Multipliers with greatest common divisor `1` lose no exchange matrix.  Let `e` be a basis of
the lattice, `d_j` positive integers and `(·, ·)` a skew-symmetric form such that
`ε_jk = (e_j, e_k) d_k` is an integer unless `j` and `k` are both frozen.  For a positive integer
`c` (the greatest common divisor of the `d_j`), the multipliers `d_j / c` and the form `c (·, ·)`
make a seed with the same basis, the same frozen indices and the same `ε_jk`. -/
theorem exists_latticeSeed_exchange_eq (e : Module.Basis I ℤ Λ) (frozen : Set I) (d : I → ℤ)
    (hd : ∀ i, 0 < d i) (form : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℚ) (hskew : ∀ x y, form x y = -form y x)
    (hint : ∀ i j, ¬(i ∈ frozen ∧ j ∈ frozen) → ∃ n : ℤ, form (e i) (e j) * d j = n) :
    ∃ (s : LatticeSeed I Λ) (c : ℤ), 0 < c ∧ s.basis = e ∧ s.frozen = frozen ∧
      (∀ i, d i = c * s.d i) ∧ (∀ x y, s.form x y = c * form x y) ∧
      ∀ i j, s.form (s.basis i) (s.basis j) * s.d j = form (e i) (e j) * d j := by
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨⟨e, frozen, d, hd, fun h => (hI.false h.some).elim, form, hskew, hint⟩, 1, one_pos,
      rfl, rfl, fun i => (one_mul _).symm, fun x y => by simp, fun i j => rfl⟩
  · obtain ⟨d', hd', hgcd⟩ := Finset.extract_gcd d (Finset.univ_nonempty (α := I))
    set c : ℤ := Finset.univ.gcd d
    have hc0 : 0 ≤ c :=
      Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd (s := Finset.univ) (f := d))
    have hcne : c ≠ 0 := fun h =>
      (hd hI.some).ne' (Finset.gcd_eq_zero_iff.1 h hI.some (Finset.mem_univ _))
    have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hcne)
    have hd'pos : ∀ i, 0 < d' i := fun i => by
      have := hd i
      rw [hd' i (Finset.mem_univ _)] at this
      exact (mul_pos_iff_of_pos_left hcpos).1 this
    refine ⟨⟨e, frozen, d', hd'pos, fun _ => hgcd, c • form, fun x y => ?_, fun i j hij => ?_⟩, c,
      hcpos, rfl, rfl, fun i => hd' i (Finset.mem_univ _), fun x y => ?_, fun i j => ?_⟩
    · simp only [LinearMap.smul_apply, zsmul_eq_mul]
      rw [hskew x y]; ring
    · obtain ⟨n, hn⟩ := hint i j hij
      refine ⟨n, ?_⟩
      simp only [LinearMap.smul_apply, zsmul_eq_mul]
      rw [← hn, hd' j (Finset.mem_univ _)]; push_cast; ring
    · simp only [LinearMap.smul_apply, zsmul_eq_mul]
    · simp only [LinearMap.smul_apply, zsmul_eq_mul]
      rw [hd' j (Finset.mem_univ _)]; push_cast; ring

end

end ClusterEnsemble.LatticeSeed.SeedModularGroupSanity
