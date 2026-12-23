/-
Tests for cohomology with supports.
-/
import Canon.AlgebraicTopology.CompactSupportCohomology.Sanity
import Canon.Lemmas.RelativeCohomology.LineGenerator
import Canon.Lemmas.RelativeCohomology.VectorSpace
import Canon.Published2.CohomologyWithSupports
import Canon.Published3.AlgebraicTopology.CompactSupportMaps

/-!
# Tests for cohomology with supports

For the family of all closed subsets the cohomology with supports is singular cohomology, for the
family that contains only the empty set it vanishes, and for the compact subsets of a Hausdorff
space it is the cohomology with compact supports.  On the real line the compact subsets and the
closed subsets that are bounded below give different answers.  Induced maps are functorial and
compatible with forgetting the supports.
-/

namespace Published2.CohomologyWithSupports.Sanity

universe u v w

open AlgebraicTopology Published3 TopologicalSpace

variable {R : Type w} [CommRing R] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {A : Type v} [AddCommGroup A] [Module R A]

/-! ### Cocycles and classes -/

/-- Value. A cochain has supports in `Φ` exactly when there is a member `K` of `Φ` such that it
vanishes on every singular simplex that does not meet `K`. -/
theorem mem_cochains_iff {Φ : Order.Ideal (Closeds X)} {n : ℕ} {φ : singularCochain X A n} :
    φ ∈ cochains R A Φ n ↔ ∃ K ∈ Φ, ∀ σ, (∀ s, SingularSimplex.toMap σ s ∉ K) → φ σ = 0 :=
  exists_congr fun _ => and_congr_right fun _ => mem_relativeCochains_iff_forall

/-- Property. The class of a cocycle with supports in `Φ` vanishes exactly when the cocycle is the
coboundary of a cochain with supports in `Φ`. -/
theorem mk_eq_zero_iff {Φ : Order.Ideal (Closeds X)} {n : ℕ} (φ : cocycles R A Φ (n + 1)) :
    (Submodule.Quotient.mk φ : cohomology R A Φ (n + 1)) = 0 ↔
      ∃ ψ ∈ cochains R A Φ n, singularCoboundary R X A n ψ = φ :=
  Submodule.Quotient.mk_eq_zero _

/-- Property. In degree zero a cocycle with supports in `Φ` is determined by its class. -/
theorem mk_eq_zero_iff_zero {Φ : Order.Ideal (Closeds X)} (φ : cocycles R A Φ 0) :
    (Submodule.Quotient.mk φ : cohomology R A Φ 0) = 0 ↔ (φ : singularCochain X A 0) = 0 :=
  Submodule.Quotient.mk_eq_zero _

/-- Value. Forgetting the supports takes the class of a cocycle to the class of the same
cocycle. -/
theorem toCohomology_mk (Φ : Order.Ideal (Closeds X)) (n : ℕ) (φ : cocycles R A Φ n) :
    toCohomology R A Φ n (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (⟨φ, φ.2.2⟩ : singularCocyclesB R X A n) :=
  rfl

/-! ### All closed subsets, and only the empty set -/

/-- Every cochain has its support in the whole space. -/
theorem cochains_top (n : ℕ) : cochains R A (⊤ : Order.Ideal (Closeds X)) n = ⊤ :=
  top_unique fun _ _ => mem_cochains_iff.2 ⟨⊤, trivial, fun _ h =>
    (h ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩ trivial).elim⟩

/-- Property. With all closed subsets as supports, the cohomology with supports is singular
cohomology. -/
theorem bijective_toCohomology_top (n : ℕ) :
    Function.Bijective (toCohomology R A (⊤ : Order.Ideal (Closeds X)) n) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [toCohomology_mk] at hc
    have h := (Submodule.Quotient.mk_eq_zero _).1 hc
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    cases n with
    | zero => exact h
    | succ n =>
      obtain ⟨ψ, hψ⟩ := h
      exact ⟨ψ, by rw [cochains_top]; trivial, hψ⟩
  · intro c
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact ⟨Submodule.Quotient.mk ⟨φ, by rw [cochains_top]; trivial, φ.2⟩, rfl⟩

/-- Property. When the empty set is the only support, the cohomology with supports vanishes. -/
theorem subsingleton_bot (n : ℕ) :
    Subsingleton (cohomology R A (⊥ : Order.Ideal (Closeds X)) n) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨⟨φ, ⟨K, hK, hφ⟩, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hK' : K = ⊥ := le_bot_iff.1 hK
  have h0 : φ = 0 := by
    subst hK'
    exact funext fun σ => mem_relativeCochains_iff_forall.1 hφ σ fun _ h => h
  subst h0
  exact Submodule.Quotient.mk_zero _

/-! ### Compact supports -/

/-- The family of the closed compact subsets of a space. -/
def compacts (X : Type u) [TopologicalSpace X] : Order.Ideal (Closeds X) where
  carrier := {K | IsCompact (K : Set X)}
  lower' _ L h hK := hK.of_isClosed_subset L.isClosed h
  nonempty' := ⟨⊥, isCompact_empty⟩
  directed' K hK L hL := ⟨K ⊔ L, hK.union hL, le_sup_left, le_sup_right⟩

/-- A cocycle that vanishes outside a compact subset of a Hausdorff space has compact supports. -/
theorem relativeCocycles_le_cocycles [T2Space X] (K : Compacts X) (n : ℕ) :
    relativeCocycles R X A (K : Set X)ᶜ n ≤ cocycles R A (compacts X) n :=
  fun _ hφ => ⟨⟨⟨K, K.isCompact.isClosed⟩, K.isCompact, hφ.1⟩, hφ.2⟩

/-- The class with compact supports of a cocycle that vanishes outside a compact subset. -/
noncomputable def ofCompact (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    [T2Space X] (K : Compacts X) (n : ℕ) :
    relativeCohomology R X A (K : Set X)ᶜ n →ₗ[R] cohomology R A (compacts X) n :=
  Submodule.mapQ _ _ (Submodule.inclusion (relativeCocycles_le_cocycles K n)) <| by
    rintro ⟨φ, hφ⟩ h
    cases n with
    | zero => exact h
    | succ m =>
      obtain ⟨ψ, hψ, h⟩ := h
      exact ⟨ψ, ⟨⟨K, K.isCompact.isClosed⟩, K.isCompact, hψ⟩, h⟩

open Classical in
/-- The comparison of cohomology with compact supports, a direct limit, with the cohomology of the
cochains with compact supports. -/
noncomputable def compare (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X] (A : Type v)
    [AddCommGroup A] [Module R A] [T2Space X] (n : ℕ) :
    compactSupportCohomology R X A n →ₗ[R] cohomology R A (compacts X) n :=
  Module.DirectLimit.lift R (Compacts X)
    (fun K : Compacts X => relativeCohomology R X A (K : Set X)ᶜ n)
    (fun _ _ h => relativeCohomology.complRestrict R A n (SetLike.coe_subset_coe.2 h))
    (fun K => ofCompact R A K n) (fun K L h c => by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      rw [relativeCohomology.complRestrict_mk]
      rfl)

open Classical in
theorem compare_ι [T2Space X] (n : ℕ) (K : Compacts X)
    (c : relativeCohomology R X A (K : Set X)ᶜ n) :
    compare R X A n (compactSupportCohomology.ι R A n K c) = ofCompact R A K n c :=
  Module.DirectLimit.lift_of (ι := Compacts X)
    (G := fun K : Compacts X => relativeCohomology R X A (K : Set X)ᶜ n)
    (fun K => ofCompact R A K n) _ c

theorem injective_compare [T2Space X] (n : ℕ) : Function.Injective (compare R X A n) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨K, c, rfl⟩ := CompactSupportCohomologySanity.exists_ι_eq n c
  rw [compare_ι] at hc
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine (CompactSupportCohomologySanity.ι_eq_zero_iff n _).2 ?_
  cases n with
  | zero =>
    refine ⟨K, le_rfl, ?_⟩
    rw [relativeCohomology.complRestrict_mk]
    exact (Submodule.Quotient.mk_eq_zero _).2 ((mk_eq_zero_iff_zero _).1 hc)
  | succ m =>
    obtain ⟨ψ, ⟨L, hL, hψ⟩, h⟩ := (mk_eq_zero_iff _).1 hc
    refine ⟨K ⊔ ⟨L, hL⟩, le_sup_left, ?_⟩
    rw [relativeCohomology.complRestrict_mk]
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨ψ, ?_, h⟩
    exact relativeCochains_le_of_subset (Set.compl_subset_compl.2 Set.subset_union_right) m hψ

theorem surjective_compare [T2Space X] (n : ℕ) : Function.Surjective (compare R X A n) := by
  intro c
  obtain ⟨⟨φ, ⟨K, hK, hφ⟩, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  let K' : Compacts X := ⟨K, hK⟩
  let φ' : relativeCocycles R X A (K' : Set X)ᶜ n := ⟨φ, hφ, hc⟩
  refine ⟨compactSupportCohomology.ι R A n K' (Submodule.Quotient.mk φ'), ?_⟩
  rw [compare_ι]
  rfl

/-- Property. On a Hausdorff space, the cohomology with supports in the family of the compact
subsets is the cohomology with compact supports, and the maps that forget the supports agree. -/
theorem exists_linearEquiv_compacts [T2Space X] (n : ℕ) :
    ∃ e : compactSupportCohomology R X A n ≃ₗ[R] cohomology R A (compacts X) n,
      ∀ c, toCohomology R A (compacts X) n (e c) = CompactSupport.toCohomology R A n c := by
  have hbij : Function.Bijective (compare R X A n) := ⟨injective_compare n, surjective_compare n⟩
  refine ⟨LinearEquiv.ofBijective (compare R X A n) hbij, fun c => ?_⟩
  obtain ⟨K, c, rfl⟩ := CompactSupportCohomologySanity.exists_ι_eq n c
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have h1 : LinearEquiv.ofBijective (compare R X A n) hbij
      (compactSupportCohomology.ι R A n K (Submodule.Quotient.mk φ)) =
        ofCompact R A K n (Submodule.Quotient.mk φ) := compare_ι n K _
  rw [h1]
  exact (compactSupportCohomology.lift_ι n
    (fun K : Compacts X => relativeCohomology.forget R X A (K : Set X)ᶜ n) _ K
    (Submodule.Quotient.mk φ)).symm

/-! ### Closed subsets of the line that are bounded below -/

/-- The family of the closed subsets of the real line that are bounded below. -/
def boundedBelow : Order.Ideal (Closeds ℝ) where
  carrier := {K | BddBelow (K : Set ℝ)}
  lower' _ _ h hK := hK.mono h
  nonempty' := ⟨⊥, bddBelow_empty⟩
  directed' K hK L hL := ⟨K ⊔ L, hK.union hL, le_sup_left, le_sup_right⟩

/-- Example. With the closed subsets that are bounded below as supports, the cohomology of the real
line vanishes in every degree.  So it is neither the cohomology of the line, which does not vanish
in degree zero, nor its cohomology with compact supports, which does not vanish in degree one. -/
theorem subsingleton_boundedBelow (n : ℕ) : Subsingleton (cohomology R A boundedBelow n) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨⟨φ, ⟨K, ⟨a, ha⟩, hφ⟩, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hs : Subsingleton (relativeCohomology R ℝ A (Set.Iio a) n) := by
    refine relativeCohomology.subsingleton_of_homotopy (R := R) (A := A) n
      ⟨fun p : unitInterval × ℝ => p.2 - (p.1 : ℝ) * (1 + |p.2 - a|), by fun_prop⟩
      (fun x => by simp) (fun t x hx => ?_) (fun x => ?_)
    · have h1 : (0 : ℝ) ≤ t := t.2.1
      have h2 := abs_nonneg (x - a)
      have h3 : x < a := hx
      change x - (t : ℝ) * (1 + |x - a|) < a
      nlinarith [mul_nonneg h1 (by linarith : (0 : ℝ) ≤ 1 + |x - a|)]
    · have h := le_abs_self (x - a)
      change x - ((1 : unitInterval) : ℝ) * (1 + |x - a|) < a
      rw [Set.Icc.coe_one, one_mul]
      linarith
  have hφ' : φ ∈ relativeCocycles R ℝ A (Set.Iio a) n :=
    ⟨relativeCochains_le_of_subset (fun x hx hK => not_lt.2 (ha hK) hx) n hφ, hc⟩
  have h := mem_relativeCoboundaries_of_subsingleton hφ'
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  cases n with
  | zero => exact h
  | succ m =>
    obtain ⟨ψ, hψ, h⟩ := h
    let L : Closeds ℝ := ⟨Set.Ici a, isClosed_Ici⟩
    have hL : L ∈ boundedBelow := ⟨a, fun _ hx => hx⟩
    have hLa : (L : Set ℝ)ᶜ ⊆ Set.Iio a := (Set.compl_Ici (a := a)).subset
    exact ⟨ψ, ⟨L, hL, relativeCochains_le_of_subset hLa m hψ⟩, h⟩

/-! ### Induced maps -/

section Map

variable {Φ : Order.Ideal (Closeds X)} {Ψ : Order.Ideal (Closeds Y)} {Θ : Order.Ideal (Closeds Z)}

/-- Property. The identity induces the identity. -/
theorem map_id (n : ℕ) (c : cohomology R A Φ n) :
    map R A (ContinuousMap.id X) (fun _ hK => hK) n c = c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- Property. The map induced by a composite is the composite of the induced maps. -/
theorem map_comp (n : ℕ) (f : C(X, Y)) (g : C(Y, Z)) (hf : ∀ K ∈ Ψ, K.preimage f.continuous ∈ Φ)
    (hg : ∀ K ∈ Θ, K.preimage g.continuous ∈ Ψ) (c : cohomology R A Θ n) :
    map R A (g.comp f) (fun K hK => hf _ (hg K hK)) n c = map R A f hf n (map R A g hg n c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- Property. Induced maps commute with forgetting the supports. -/
theorem toCohomology_map (n : ℕ) (f : C(X, Y)) (hf : ∀ K ∈ Ψ, K.preimage f.continuous ∈ Φ)
    (c : cohomology R A Ψ n) :
    toCohomology R A Φ n (map R A f hf n c) =
      singularCohomologyB.map R A n f (toCohomology R A Ψ n c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

end Map

/-! ### The shift of the integers -/

/-- The value at a point of a class of degree zero. -/
noncomputable def valueAt (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    (Φ : Order.Ideal (Closeds X)) (x : X) : cohomology R A Φ 0 →ₗ[R] A :=
  Submodule.liftQ _ ((LinearMap.proj (SingularSimplex.vertexAt x)).comp (cocycles R A Φ 0).subtype)
    fun φ hφ => congrFun (show (φ : singularCochain X A 0) = 0 from hφ) (SingularSimplex.vertexAt x)

/-- The value at `x` of the pull-back of a class along `f` is the value of the class at `f x`. -/
theorem valueAt_map {Φ : Order.Ideal (Closeds X)} {Ψ : Order.Ideal (Closeds Y)} (f : C(X, Y))
    (hf : ∀ K ∈ Ψ, K.preimage f.continuous ∈ Φ) (c : cohomology R A Ψ 0) (x : X) :
    valueAt R A Φ x (map R A f hf 0 c) = valueAt R A Ψ (f x) c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- The shift `n ↦ n + 1` of the integers. -/
def shift : C(ℤ, ℤ) := ⟨fun n => n + 1, continuous_of_discreteTopology⟩

theorem preimage_shift_mem (K : Closeds ℤ) (hK : K ∈ compacts ℤ) :
    K.preimage shift.continuous ∈ compacts ℤ := by
  have h : ((K : Set ℤ)).Finite := isCompact_iff_finite.1 hK
  exact isCompact_iff_finite.2 (h.preimage (f := shift) (add_left_injective (1 : ℤ)).injOn)

/-- Example. The shift of the integers acts on their cohomology with finite supports: the class of
degree zero with value `a` at `k` and `0` elsewhere goes to the class with value `a` at `k - 1` and
`0` elsewhere, as in the Laurent polynomials. -/
theorem exists_valueAt_map_shift (a : A) (k : ℤ) :
    ∃ c : cohomology R A (compacts ℤ) 0,
      (∀ n, valueAt R A (compacts ℤ) n c = if n = k then a else 0) ∧
        ∀ n, valueAt R A (compacts ℤ) n (map R A shift preimage_shift_mem 0 c) =
          if n = k - 1 then a else 0 := by
  let g : ℤ → A := fun n => if n = k then a else 0
  have hc : singularCoboundary R ℤ A 0 (functionCochain A g) = 0 := by
    funext τ
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_eq_const τ
    rw [singularCoboundary_apply_const, if_pos Even.zero]
    rfl
  have hK : functionCochain A g ∈ relativeCochains R ℤ A (({k} : Set ℤ))ᶜ 0 :=
    mem_relativeCochains_iff_forall.2 fun σ hσ => if_neg (hσ default)
  let φ : cocycles R A (compacts ℤ) 0 :=
    ⟨functionCochain A g, ⟨⟨{k}, isClosed_singleton⟩, isCompact_singleton, hK⟩, hc⟩
  have h0 : ∀ n, valueAt R A (compacts ℤ) n (Submodule.Quotient.mk φ) = g n := fun n =>
    functionCochain_vertexAt g n
  refine ⟨Submodule.Quotient.mk φ, h0, fun n => ?_⟩
  rw [valueAt_map, h0]
  exact if_congr eq_sub_iff_add_eq.symm rfl rfl

end Published2.CohomologyWithSupports.Sanity
