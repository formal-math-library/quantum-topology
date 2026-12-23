/-
Tests for the connecting homomorphism of two families of supports.
-/
import Canon.Lemmas.RelativeCohomology.StepClass
import Canon.Published2.CohomologyWithSupports.Connecting
import Canon.Published2.CohomologyWithSupports.Sanity

/-!
# Tests for the connecting homomorphism of two families of supports

* The class of a cocycle `β` goes to the class of `ζ` exactly when `β = φ + ψ` and `ζ = δ φ` for
  cochains `φ` and `ψ` with supports in the two families.
* The long sequence is exact at both places next to the connecting homomorphism.
* Interchanging the two families changes the sign.
* On the real line, with the closed subsets that are bounded below and those that are bounded above,
  the connecting homomorphism is an isomorphism of the cohomology in degree `n` with that with
  compact supports in degree `n + 1`, and takes the class `1` to the class with value `1` on a path
  from `-1` to `1`.
-/

namespace Published2.CohomologyWithSupports.ConnectingSanity

universe u v w

open AlgebraicTopology TopologicalSpace

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v} [AddCommGroup A]
  [Module R A] {Φ Ψ : Order.Ideal (Closeds X)}

/-! ### The value on classes of cocycles -/

/-- Value. The class of a cocycle `β` goes to the class of `ζ` exactly when `β` is the sum of a
cochain `φ` with supports in `Φ` and a cochain with supports in `Ψ`, and `ζ` is the coboundary
of `φ`. -/
theorem connecting_mk_eq_mk_iff (h : Φ ⊔ Ψ = ⊤) {n : ℕ} (β : singularCocyclesB R X A n)
    (ζ : cocycles R A (Φ ⊓ Ψ) (n + 1)) :
    connecting R A h n (Submodule.Quotient.mk β) = Submodule.Quotient.mk ζ ↔
      ∃ φ ∈ cochains R A Φ n, ∃ ψ ∈ cochains R A Ψ n,
        φ + ψ = (β : singularCochain X A n) ∧ singularCoboundary R X A n φ = ζ := by
  constructor
  · intro hβ
    obtain ⟨φ, hφ, ψ, hψ, hc, hz, h1, h2⟩ :=
      (existsUnique_connecting h (Submodule.Quotient.mk β)).choose_spec.1
    obtain ⟨γ, hγ, η, hη, hγη, hγ0⟩ := exists_add_eq_sub h h1
    obtain ⟨χ, ⟨K, hK, hχ⟩, h3⟩ := (Submodule.Quotient.eq _).1 (hβ.symm.trans h2)
    refine ⟨φ + γ + χ, Submodule.add_mem _ (Submodule.add_mem _ hφ hγ) ⟨K, hK.1, hχ⟩, ψ + η - χ,
      Submodule.sub_mem _ (Submodule.add_mem _ hψ hη) ⟨K, hK.2, hχ⟩, ?_, ?_⟩
    · have h0 : γ + η = β - (φ + ψ) := hγη
      rw [eq_sub_of_add_eq h0]
      abel
    · rw [map_add, map_add, hγ0, add_zero, h3]
      exact add_sub_cancel _ _
  · rintro ⟨φ, hφ, ψ, hψ, hβ, hζ⟩
    refine ((existsUnique_connecting h (Submodule.Quotient.mk β)).choose_spec.2 _
      ⟨φ, hφ, ψ, hψ, hβ ▸ β.2, hζ ▸ ζ.2, ?_, ?_⟩).symm
    · exact congrArg Submodule.Quotient.mk (Subtype.ext hβ.symm)
    · exact congrArg Submodule.Quotient.mk (Subtype.ext hζ.symm)

/-! ### Exactness -/

/-- Property. The classes that the connecting homomorphism takes to zero are the sums of a class
with supports in `Φ` and a class with supports in `Ψ`. -/
theorem connecting_eq_zero_iff (h : Φ ⊔ Ψ = ⊤) {n : ℕ} (c : singularCohomologyB R X A n) :
    connecting R A h n c = 0 ↔
      ∃ a b, toCohomology R A Φ n a + toCohomology R A Ψ n b = c := by
  constructor
  · intro hc
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨φ, hφ, ψ, hψ, hβ, h0⟩ := (connecting_mk_eq_mk_iff h β 0).1 hc
    have h0' : singularCoboundary R X A n ψ = 0 := by
      have h1 : singularCoboundary R X A n (φ + ψ) = 0 := by
        rw [hβ]
        exact β.2
      rw [map_add, h0, Submodule.coe_zero, zero_add] at h1
      exact h1
    exact ⟨Submodule.Quotient.mk ⟨φ, hφ, h0⟩, Submodule.Quotient.mk ⟨ψ, hψ, h0'⟩,
      congrArg Submodule.Quotient.mk (Subtype.ext hβ)⟩
  · rintro ⟨a, b, rfl⟩
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have hβ : (φ : singularCochain X A n) + ψ ∈ singularCocyclesB R X A n :=
      Submodule.add_mem _ φ.2.2 ψ.2.2
    exact (connecting_mk_eq_mk_iff h ⟨_, hβ⟩ 0).2 ⟨φ, φ.2.1, ψ, ψ.2.1, rfl, φ.2.2⟩

/-- Property. The classes in the image of the connecting homomorphism are those that vanish both
with supports in `Φ` and with supports in `Ψ`. -/
theorem mem_range_connecting_iff (h : Φ ⊔ Ψ = ⊤) {n : ℕ}
    (z : cohomology R A (Φ ⊓ Ψ) (n + 1)) :
    z ∈ LinearMap.range (connecting R A h n) ↔
      map R A (ContinuousMap.id X) (fun _ hK => hK.1 : ∀ K ∈ Φ ⊓ Ψ, _ ∈ Φ) (n + 1) z = 0 ∧
        map R A (ContinuousMap.id X) (fun _ hK => hK.2 : ∀ K ∈ Φ ⊓ Ψ, _ ∈ Ψ) (n + 1) z = 0 := by
  obtain ⟨ζ, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨φ, hφ, ψ, hψ, hβ, h0⟩ := (connecting_mk_eq_mk_iff h β ζ).1 hc
    refine ⟨(Submodule.Quotient.mk_eq_zero _).2 ⟨φ, hφ, h0⟩,
      (Submodule.Quotient.mk_eq_zero _).2 ⟨-ψ, Submodule.neg_mem _ hψ, ?_⟩⟩
    have h1 : singularCoboundary R X A n (φ + ψ) = 0 := by
      rw [hβ]
      exact β.2
    rw [map_add, h0] at h1
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left h1).symm
  · rintro ⟨h1, h2⟩
    obtain ⟨φ, hφ, hφζ⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
    obtain ⟨ψ, hψ, hψζ⟩ := (Submodule.Quotient.mk_eq_zero _).1 h2
    have hβ : singularCoboundary R X A n (φ - ψ) = 0 := by
      rw [map_sub, hφζ, hψζ]
      exact sub_self _
    exact ⟨Submodule.Quotient.mk ⟨φ - ψ, hβ⟩, (connecting_mk_eq_mk_iff h _ ζ).2
      ⟨φ, hφ, -ψ, Submodule.neg_mem _ hψ, (sub_eq_add_neg φ ψ).symm, hφζ⟩⟩

/-- Property. When the two families are interchanged the connecting homomorphism changes its
sign. -/
theorem connecting_swap (h : Φ ⊔ Ψ = ⊤) (h' : Ψ ⊔ Φ = ⊤) {n : ℕ} (c : singularCohomologyB R X A n) :
    map R A (ContinuousMap.id X) (fun _ hK => ⟨hK.2, hK.1⟩ : ∀ K ∈ Ψ ⊓ Φ, _ ∈ Φ ⊓ Ψ) (n + 1)
      (connecting R A h' n c) = - connecting R A h n c := by
  obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨ζ, hζ⟩ := Submodule.Quotient.mk_surjective _
    (connecting R A h' n (Submodule.Quotient.mk β))
  obtain ⟨ψ, hψ, φ, hφ, hβ, h0⟩ := (connecting_mk_eq_mk_iff h' β ζ).1 hζ.symm
  let ζ' : cocycles R A (Φ ⊓ Ψ) (n + 1) :=
    ⟨ζ, ζ.2.1.imp fun _ hK => ⟨⟨hK.1.2, hK.1.1⟩, hK.2⟩, ζ.2.2⟩
  have key : connecting R A h n (Submodule.Quotient.mk β) = Submodule.Quotient.mk (-ζ') := by
    refine (connecting_mk_eq_mk_iff h β (-ζ')).2 ⟨φ, hφ, ψ, hψ, (add_comm φ ψ).trans hβ, ?_⟩
    have h1 : singularCoboundary R X A n (ψ + φ) = 0 := by
      rw [hβ]
      exact β.2
    rw [map_add, h0] at h1
    exact eq_neg_of_add_eq_zero_right h1
  rw [← hζ, key, Submodule.Quotient.mk_neg, neg_neg]
  rfl

/-! ### The real line -/

/-- The family of the closed subsets of the real line that are bounded above. -/
def boundedAbove : Order.Ideal (Closeds ℝ) where
  carrier := {K | BddAbove (K : Set ℝ)}
  lower' _ _ h hK := hK.mono h
  nonempty' := ⟨⊥, bddAbove_empty⟩
  directed' K hK L hL := ⟨K ⊔ L, hK.union hL, le_sup_left, le_sup_right⟩

/-- Value. The closed subsets of the real line that are bounded below and above are the compact
ones. -/
theorem boundedBelow_inf_boundedAbove :
    Sanity.boundedBelow ⊓ boundedAbove = Sanity.compacts ℝ := by
  ext K
  exact ⟨fun hK => Metric.isCompact_of_isClosed_isBounded K.isClosed
    (isBounded_iff_bddBelow_bddAbove.2 hK), fun hK => ⟨hK.bddBelow, hK.bddAbove⟩⟩

/-- Every closed subset of the real line is the union of one that is bounded below and one that is
bounded above. -/
theorem boundedBelow_sup_boundedAbove : Sanity.boundedBelow ⊔ boundedAbove = ⊤ := by
  refine top_unique fun K _ => ⟨⟨Set.Ici 0, isClosed_Ici⟩, ⟨0, fun _ hx => hx⟩,
    ⟨Set.Iic 0, isClosed_Iic⟩, ⟨0, fun _ hx => hx⟩, fun x _ => ?_⟩
  exact (le_total 0 x).imp id id

/-- The cohomology of the real line with supports in the closed subsets that are bounded above
vanishes. -/
theorem subsingleton_boundedAbove (n : ℕ) : Subsingleton (cohomology R A boundedAbove n) := by
  let f : C(ℝ, ℝ) := ⟨Neg.neg, continuous_neg⟩
  have h1 : ∀ K ∈ boundedAbove, K.preimage f.continuous ∈ Sanity.boundedBelow :=
    fun K ⟨b, hb⟩ => ⟨-b, fun x hx => neg_le.1 (hb hx)⟩
  have h2 : ∀ K ∈ Sanity.boundedBelow, K.preimage f.continuous ∈ boundedAbove :=
    fun K ⟨b, hb⟩ => ⟨-b, fun x hx => le_neg.1 (hb hx)⟩
  have hf : f.comp f = ContinuousMap.id ℝ := ContinuousMap.ext neg_neg
  have hid (g : C(ℝ, ℝ)) (hg : ∀ K ∈ boundedAbove, K.preimage g.continuous ∈ boundedAbove)
      (h : g = ContinuousMap.id ℝ) (c : cohomology R A boundedAbove n) : map R A g hg n c = c := by
    subst h
    exact Sanity.map_id n c
  have h0 := Sanity.subsingleton_boundedBelow (R := R) (A := A) n
  refine subsingleton_of_forall_eq 0 fun c => ?_
  have h3 := Sanity.map_comp n f f h2 h1 c
  rw [Subsingleton.elim (map R A f h1 n c) 0, map_zero] at h3
  exact (hid _ _ hf c).symm.trans h3

/-- Example. On the real line the connecting homomorphism is an isomorphism of the cohomology in
degree `n` with the cohomology with compact supports in degree `n + 1`. -/
theorem bijective_connecting_real (n : ℕ) :
    Function.Bijective (connecting R A boundedBelow_sup_boundedAbove n) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    obtain ⟨a, b, rfl⟩ := (connecting_eq_zero_iff _ c).1 hc
    have h1 := Sanity.subsingleton_boundedBelow (R := R) (A := A) n
    have h2 := subsingleton_boundedAbove (R := R) (A := A) n
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, map_zero, map_zero, add_zero]
  · have h1 := Sanity.subsingleton_boundedBelow (R := R) (A := A) (n + 1)
    have h2 := subsingleton_boundedAbove (R := R) (A := A) (n + 1)
    exact fun z => (mem_range_connecting_iff _ z).2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Value. On the real line the connecting homomorphism takes the class of degree zero with value
`a` to the class of a cocycle with value `a` on every path from a negative to a positive number. -/
theorem connecting_real_const (a : A) :
    ∃ (β : singularCocyclesB R ℝ A 0) (ζ : cocycles R A (Sanity.boundedBelow ⊓ boundedAbove) 1),
      (∀ σ, (β : singularCochain ℝ A 0) σ = a) ∧
        connecting R A boundedBelow_sup_boundedAbove 0 (Submodule.Quotient.mk β) =
          Submodule.Quotient.mk ζ ∧
        ∀ (x y : ℝ) (p : Path x y), x < 0 → 0 < y →
          (ζ : singularCochain ℝ A 1) (SingularSimplex.ofPath p) = a := by
  let g : ℝ → A := fun x => if 0 < x then a else 0
  have hφ : functionCochain A g ∈ cochains R A Sanity.boundedBelow 0 := by
    refine Sanity.mem_cochains_iff.2
      ⟨⟨Set.Ici 0, isClosed_Ici⟩, ⟨0, fun _ hx => hx⟩, fun σ hσ => ?_⟩
    exact if_neg fun h => hσ default h.le
  have hψ : functionCochain A (fun x => a - g x) ∈ cochains R A boundedAbove 0 := by
    refine Sanity.mem_cochains_iff.2
      ⟨⟨Set.Iic 0, isClosed_Iic⟩, ⟨0, fun _ hx => hx⟩, fun σ hσ => ?_⟩
    exact sub_eq_zero.2 (if_pos (not_le.1 (hσ default))).symm
  have hsum : functionCochain A g + functionCochain A (fun x => a - g x) =
      functionCochain A fun _ => a := funext fun σ => add_sub_cancel _ a
  have hc : functionCochain A (fun _ : ℝ => a) ∈ singularCocyclesB R ℝ A 0 :=
    mem_singularCocycles_zero_iff.2 fun x y _ => by
      rw [functionCochain_vertexAt, functionCochain_vertexAt]
  have hζ : singularCoboundary R ℝ A 0 (functionCochain A g) ∈
      cocycles R A (Sanity.boundedBelow ⊓ boundedAbove) 1 := by
    refine ⟨mem_cochains_inf boundedBelow_sup_boundedAbove (singularCoboundary_mem_cochains hφ) ?_,
      singularCoboundary_sq_apply R ℝ A 0 _⟩
    rw [eq_sub_of_add_eq hsum, map_sub, show singularCoboundary R ℝ A 0 _ = 0 from hc, zero_sub]
    exact Submodule.neg_mem _ (singularCoboundary_mem_cochains hψ)
  refine ⟨⟨_, hc⟩, ⟨_, hζ⟩, fun _ => rfl, (connecting_mk_eq_mk_iff _ _ _).2
    ⟨_, hφ, _, hψ, hsum, rfl⟩, fun x y p hx hy => ?_⟩
  change singularCoboundary R ℝ A 0 (functionCochain A g) (SingularSimplex.ofPath p) = a
  rw [singularCoboundary_zero_ofPath, functionCochain_vertexAt, functionCochain_vertexAt]
  exact (congrArg₂ (· - ·) (if_pos hy) (if_neg hx.not_gt)).trans (sub_zero a)

end Published2.CohomologyWithSupports.ConnectingSanity
