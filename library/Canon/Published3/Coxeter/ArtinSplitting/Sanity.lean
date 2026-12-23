import Canon.Lemmas.Coxeter.ArtinTits
import Canon.Published3.Coxeter.ArtinSplitting
import Mathlib.GroupTheory.PushoutI

/-!
# Tests for the splitting of an Artin group

* At an infinite bond the Artin group is the amalgamated product of the two factors over the
  standard parabolic subgroup of the other indices, which is the intersection of the factors.
* The free group on two generators is split into two infinite cyclic groups.
* In type `A₂` the two factors do not split the group.
-/

namespace Published3.Coxeter.ArtinSplittingSanity

open CoxeterMatrix CoxeterSystem

variable {B : Type*} (M : CoxeterMatrix B)

/-- A homomorphism on a standard parabolic subgroup is determined by its values on the generators.
-/
theorem hom_ext_artinParabolicSubgroup {T : Set B} {G : Type*} [Group G]
    {f g : artinParabolicSubgroup M T →* G}
    (h : ∀ (t : B) (ht : t ∈ T), f ⟨M.braidGenerator t, Subgroup.subset_closure ⟨t, ht, rfl⟩⟩ =
      g ⟨M.braidGenerator t, Subgroup.subset_closure ⟨t, ht, rfl⟩⟩) : f = g := by
  have key : ∀ x (hx : x ∈ Subgroup.closure (M.braidGenerator '' T)), f ⟨x, hx⟩ = g ⟨x, hx⟩ :=
    fun x hx => by
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨t, ht, rfl⟩ := hx
        exact h t ht
      | one => exact (map_one f).trans (map_one g).symm
      | mul x y hx hy h1 h2 =>
        exact (map_mul f ⟨x, hx⟩ ⟨y, hy⟩).trans
          ((congrArg₂ _ h1 h2).trans (map_mul g ⟨x, hx⟩ ⟨y, hy⟩).symm)
      | inv x hx h1 =>
        exact (map_inv f ⟨x, hx⟩).trans ((congrArg _ h1).trans (map_inv g ⟨x, hx⟩).symm)
  exact MonoidHom.ext fun ⟨x, hx⟩ => key x hx

/-- The generators of a standard parabolic subgroup satisfy the braid relations under every
homomorphism from it. -/
theorem prod_map_braidWord {T : Set B} {G : Type*} [Group G] (f : artinParabolicSubgroup M T →* G)
    {g : B → G}
    (hg : ∀ (t : B) (ht : t ∈ T),
      g t = f ⟨M.braidGenerator t, Subgroup.subset_closure ⟨t, ht, rfl⟩⟩) {i j : B} (hi : i ∈ T)
    (hj : j ∈ T) : ((braidWord M i j).map g).prod = ((braidWord M j i).map g).prod := by
  have h := M.braidGenerator_braidWord i j
  set x : artinParabolicSubgroup M T :=
    ⟨M.braidGenerator i, Subgroup.subset_closure ⟨i, hi, rfl⟩⟩ with hx
  set y : artinParabolicSubgroup M T :=
    ⟨M.braidGenerator j, Subgroup.subset_closure ⟨j, hj, rfl⟩⟩ with hy
  simp only [braidWord, prod_map_alternatingWord] at h ⊢
  have h1 : (if Even (M i j) then 1 else y) * (x * y) ^ (M i j / 2) =
      (if Even (M j i) then 1 else x) * (y * x) ^ (M j i / 2) := Subtype.ext <| by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, apply_ite Subtype.val, apply_ite Subtype.val]
    exact h
  rw [hg i hi, hg j hj, ← hx, ← hy]
  simpa only [map_mul, map_pow, apply_ite f, map_one] using congrArg f h1

/-- Property. At an infinite bond the Artin group has the universal property of the amalgamated
product: two homomorphisms on the factors that agree on the standard parabolic subgroup of the
indices other than `s` and `t` have exactly one common extension. -/
theorem existsUnique_hom {s t : B} (hst : M s t = 0) {G : Type*} [Group G]
    (f : splitFactor M s t 0 →* G) (g : splitFactor M s t 1 →* G)
    (hfg : ∀ x ∈ artinParabolicSubgroup M {s, t}ᶜ, ∀ (h0 : x ∈ splitFactor M s t 0)
      (h1 : x ∈ splitFactor M s t 1), f ⟨x, h0⟩ = g ⟨x, h1⟩) :
    ∃! ψ : M.BraidGroup →* G, (∀ x : splitFactor M s t 0, ψ x = f x) ∧
      ∀ x : splitFactor M s t 1, ψ x = g x := by
  classical
  change artinParabolicSubgroup M {t}ᶜ →* G at f
  change artinParabolicSubgroup M {s}ᶜ →* G at g
  have hne : s ≠ t := by
    rintro rfl
    simp at hst
  set k : B → G := fun u =>
    if hu : u ∈ ({t}ᶜ : Set B) then
      f ⟨M.braidGenerator u, Subgroup.subset_closure ⟨u, hu, rfl⟩⟩
    else g ⟨M.braidGenerator t, Subgroup.subset_closure ⟨t, hne.symm, rfl⟩⟩ with hk
  have hk0 : ∀ (u : B) (hu : u ∈ ({t}ᶜ : Set B)),
      k u = f ⟨M.braidGenerator u, Subgroup.subset_closure ⟨u, hu, rfl⟩⟩ := fun u hu => dif_pos hu
  have hk1 : ∀ (u : B) (hu : u ∈ ({s}ᶜ : Set B)),
      k u = g ⟨M.braidGenerator u, Subgroup.subset_closure ⟨u, hu, rfl⟩⟩ := fun u hu => by
    by_cases hut : u = t
    · subst hut
      exact dif_neg (by simp)
    · rw [hk0 u hut]
      exact hfg _ (Subgroup.subset_closure ⟨u, by simp [hut, show u ≠ s from hu], rfl⟩) _ _
  have hrel : ∀ i j, ((braidWord M i j).map k).prod = ((braidWord M j i).map k).prod := by
    intro i j
    by_cases hi : i = t
    · by_cases hj : j = s
      · rw [braidWord, braidWord, hi, hj, hst, M.symmetric t s, hst]
        rfl
      · exact prod_map_braidWord M g hk1 (hi ▸ hne.symm) hj
    · by_cases hj : j = t
      · by_cases hi' : i = s
        · rw [braidWord, braidWord, hi', hj, hst, M.symmetric t s, hst]
          rfl
        · exact prod_map_braidWord M g hk1 hi' (hj ▸ hne.symm)
      · exact prod_map_braidWord M f hk0 hi hj
  have hψ : ∀ u, BraidGroup.lift k hrel (M.braidGenerator u) = k u := fun u =>
    BraidGroup.lift_braidGenerator _ _ u
  refine ⟨BraidGroup.lift k hrel, ⟨fun x => ?_, fun x => ?_⟩, fun ψ ⟨h0, h1⟩ => ?_⟩
  · exact DFunLike.congr_fun
      (f := (BraidGroup.lift k hrel).comp (artinParabolicSubgroup M {t}ᶜ).subtype)
      (hom_ext_artinParabolicSubgroup M fun u hu => (hψ u).trans (hk0 u hu)) x
  · exact DFunLike.congr_fun
      (f := (BraidGroup.lift k hrel).comp (artinParabolicSubgroup M {s}ᶜ).subtype)
      (hom_ext_artinParabolicSubgroup M fun u hu => (hψ u).trans (hk1 u hu)) x
  · refine BraidGroup.hom_ext fun u => ?_
    rw [hψ]
    by_cases hu : u = t
    · have hus : u ∈ ({s}ᶜ : Set B) := hu ▸ hne.symm
      rw [hk1 u hus]
      exact h1 ⟨_, Subgroup.subset_closure ⟨u, hus, rfl⟩⟩
    · rw [hk0 u hu]
      exact h0 ⟨_, Subgroup.subset_closure ⟨u, hu, rfl⟩⟩

/-- A group is the pushout of two subgroups that generate it when the inclusions of the subgroups in
the pushout have a common extension. -/
theorem bijective_lift {K : Type*} [Group K] {G : Fin 2 → Subgroup K} {H : Subgroup K}
    (h : ∀ i, H ≤ G i) (ψ : K →* Monoid.PushoutI fun i => Subgroup.inclusion (h i))
    (hψ : ∀ i (x : G i), ψ x = Monoid.PushoutI.of i x) (hG : G 0 ⊔ G 1 = ⊤) :
    Function.Bijective (Monoid.PushoutI.lift (φ := fun i => Subgroup.inclusion (h i))
      (fun i => (G i).subtype) H.subtype fun i =>
        Subgroup.subtype_comp_inclusion (h i)) := by
  have hF : ∀ i (x : G i), Monoid.PushoutI.lift (φ := fun i => Subgroup.inclusion (h i))
      (fun i => (G i).subtype) H.subtype (fun i => Subgroup.subtype_comp_inclusion (h i))
        (Monoid.PushoutI.of i x) = x := fun i x => by
    rw [Monoid.PushoutI.lift_of, Subgroup.subtype_apply]
  set F := Monoid.PushoutI.lift (φ := fun i => Subgroup.inclusion (h i)) (fun i => (G i).subtype)
    H.subtype fun i => Subgroup.subtype_comp_inclusion (h i)
  have hinv : ψ.comp F = MonoidHom.id _ := Monoid.PushoutI.hom_ext_nonempty fun i =>
    MonoidHom.ext fun x => (congrArg ψ (hF i x)).trans (hψ i x)
  refine ⟨Function.LeftInverse.injective (g := ψ) fun x => DFunLike.congr_fun hinv x, ?_⟩
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hG]
  exact sup_le (fun x hx => ⟨_, hF 0 ⟨x, hx⟩⟩) fun x hx => ⟨_, hF 1 ⟨x, hx⟩⟩

/-- Two subgroups whose pushout embeds in the group meet in the common subgroup. -/
theorem inf_eq_of_injective_lift {K : Type*} [Group K] {G : Fin 2 → Subgroup K} {H : Subgroup K}
    (h : ∀ i, H ≤ G i) (hF : Function.Injective (Monoid.PushoutI.lift
      (φ := fun i => Subgroup.inclusion (h i)) (fun i => (G i).subtype) H.subtype fun i =>
        Subgroup.subtype_comp_inclusion (h i))) : G 0 ⊓ G 1 = H := by
  refine le_antisymm (fun x ⟨h0, h1⟩ => ?_) (le_inf (h 0) (h 1))
  have h2 : (Monoid.PushoutI.of (φ := fun i => Subgroup.inclusion (h i)) 0 ⟨x, h0⟩) =
      Monoid.PushoutI.of (φ := fun i => Subgroup.inclusion (h i)) 1 ⟨x, h1⟩ := hF <| by
    rw [Monoid.PushoutI.lift_of, Monoid.PushoutI.lift_of, Subgroup.subtype_apply,
      Subgroup.subtype_apply]
  have h3 := Monoid.PushoutI.inf_of_range_eq_base_range (φ := fun i => Subgroup.inclusion (h i))
    (fun i => Subgroup.inclusion_injective (h i)) (zero_ne_one : (0 : Fin 2) ≠ 1)
  obtain ⟨y, hy⟩ := h3.le ⟨⟨⟨x, h0⟩, rfl⟩, ⟨⟨x, h1⟩, h2.symm⟩⟩
  have h4 := congrArg (Monoid.PushoutI.lift (φ := fun i => Subgroup.inclusion (h i))
    (fun i => (G i).subtype) H.subtype fun i => Subgroup.subtype_comp_inclusion (h i)) hy
  rw [Monoid.PushoutI.lift_base, Monoid.PushoutI.lift_of, Subgroup.subtype_apply,
    Subgroup.subtype_apply] at h4
  have h5 : (y : K) = x := h4
  exact h5 ▸ y.2

/-- Property. At an infinite bond the two factors generate the Artin group. -/
theorem splitFactor_sup {s t : B} (hst : M s t = 0) :
    splitFactor M s t 0 ⊔ splitFactor M s t 1 = ⊤ := by
  rw [eq_top_iff, ← M.closure_range_braidGenerator, Subgroup.closure_le]
  rintro _ ⟨u, rfl⟩
  by_cases hu : u = t
  · have hus : u ∈ ({s}ᶜ : Set B) := by
      rintro rfl
      simp [← hu] at hst
    exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨u, hus, rfl⟩)
  · exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨u, hu, rfl⟩)

/-- Property. At an infinite bond the Artin group is the pushout of the two factors over the
standard parabolic subgroup of the indices other than `s` and `t`. -/
theorem bijective_pushout {s t : B} (hst : M s t = 0)
    (h : ∀ i, artinParabolicSubgroup M {s, t}ᶜ ≤ splitFactor M s t i) :
    Function.Bijective (Monoid.PushoutI.lift (φ := fun i => Subgroup.inclusion (h i))
      (fun i => (splitFactor M s t i).subtype) (artinParabolicSubgroup M {s, t}ᶜ).subtype fun i =>
        Subgroup.subtype_comp_inclusion (h i)) := by
  obtain ⟨ψ, ⟨h0, h1⟩, -⟩ := existsUnique_hom M hst
    (Monoid.PushoutI.of (φ := fun i => Subgroup.inclusion (h i)) 0)
    (Monoid.PushoutI.of (φ := fun i => Subgroup.inclusion (h i)) 1) fun x hx _ _ =>
      (Monoid.PushoutI.of_apply_eq_base (fun i => Subgroup.inclusion (h i)) 0 ⟨x, hx⟩).trans
        (Monoid.PushoutI.of_apply_eq_base (fun i => Subgroup.inclusion (h i)) 1 ⟨x, hx⟩).symm
  exact bijective_lift h ψ (Fin.forall_fin_two.2 ⟨h0, h1⟩) (splitFactor_sup M hst)

/-- Property. At an infinite bond the intersection of the two factors is the standard parabolic
subgroup of the indices other than `s` and `t`. -/
theorem splitFactor_inf {s t : B} (hst : M s t = 0) :
    splitFactor M s t 0 ⊓ splitFactor M s t 1 = artinParabolicSubgroup M {s, t}ᶜ := by
  have h : ∀ i, artinParabolicSubgroup M {s, t}ᶜ ≤ splitFactor M s t i := Fin.forall_fin_two.2
    ⟨Subgroup.closure_mono (Set.image_mono fun x hx hxt => hx (.inr hxt)),
      Subgroup.closure_mono (Set.image_mono fun x hx hxs => hx (.inl hxs))⟩
  exact inf_eq_of_injective_lift h (bijective_pushout M hst h).1

/-- Value. For two indices the factors are the cyclic groups generated by the two generators. -/
theorem splitFactor_two (M : CoxeterMatrix (Fin 2)) :
    splitFactor M 0 1 =
      ![Subgroup.zpowers (M.braidGenerator 0), Subgroup.zpowers (M.braidGenerator 1)] := by
  have h0 : ({1}ᶜ : Set (Fin 2)) = {0} := by ext x; fin_cases x <;> simp
  have h1 : ({0}ᶜ : Set (Fin 2)) = {1} := by ext x; fin_cases x <;> simp
  rw [splitFactor, h0, h1, artinParabolicSubgroup, artinParabolicSubgroup, Set.image_singleton,
    Set.image_singleton, ← Subgroup.zpowers_eq_closure, ← Subgroup.zpowers_eq_closure]

/-- Non-example. In type `A₂`, where the bond is finite, the two factors do not split the Artin
group: the homomorphism to the integers with the values `1` on `σ 0` and `0` on `σ 1` does not
extend. -/
theorem not_exists_hom_typeA₂ :
    ¬ ∀ (f : splitFactor (CoxeterMatrix.A 2) 0 1 0 →* Multiplicative ℤ)
      (g : splitFactor (CoxeterMatrix.A 2) 0 1 1 →* Multiplicative ℤ),
      ∃ ψ : (CoxeterMatrix.A 2).BraidGroup →* Multiplicative ℤ,
        (∀ x : splitFactor (CoxeterMatrix.A 2) 0 1 0, ψ x = f x) ∧
          ∀ x : splitFactor (CoxeterMatrix.A 2) 0 1 1, ψ x = g x := fun h => by
  obtain ⟨ψ, h0, h1⟩ := h ((BraidGroup.exponentSum (CoxeterMatrix.A 2)).comp (Subgroup.subtype _)) 1
  have e0 : ψ ((CoxeterMatrix.A 2).braidGenerator 0) = Multiplicative.ofAdd 1 :=
    (h0 ⟨(CoxeterMatrix.A 2).braidGenerator 0, Subgroup.subset_closure ⟨0, by simp, rfl⟩⟩).trans
      (BraidGroup.exponentSum_braidGenerator (CoxeterMatrix.A 2) 0)
  have e1 : ψ ((CoxeterMatrix.A 2).braidGenerator 1) = 1 :=
    h1 ⟨(CoxeterMatrix.A 2).braidGenerator 1, Subgroup.subset_closure ⟨1, by simp, rfl⟩⟩
  have h2 := congrArg ψ ((CoxeterMatrix.A 2).braidGenerator_braid (i := 0) (i' := 1) (by decide))
  simp only [map_mul, e0, e1, mul_one, one_mul] at h2
  exact absurd h2 (by decide)

end Published3.Coxeter.ArtinSplittingSanity
