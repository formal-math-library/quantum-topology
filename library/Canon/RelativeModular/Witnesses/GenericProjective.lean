/-
Simple objects of a semisimple degree of a graded category are projective, and ideals that hold such
an object.
-/
import Canon.Lemmas.TensorCat.DualProjective
import Canon.ModifiedTrace
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Semisimple degrees and ideals

In a linear category in which every object is a finite direct sum of homogeneous objects, let `g` be
a degree whose objects are finite direct sums of simple ones.  Then the simple objects of degree `g`
are projective: the morphisms out of such an object `V` into an object `F` are dual to the morphisms
from `F` to `V`, so that an epimorphism `E ⟶ F` is surjective on the morphisms out of `V`.

* `RelativeModular.projective_of_semisimple`: the simple objects of degree `g` are projective.
* `RelativeModular.mem_of_projective`: an ideal of a braided category with duals that holds an
  object with an epimorphism as evaluation contains every projective object.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace RelativeModular

section Semisimple

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {G : Type*} {𝒞 : G → ObjectProperty C} {g : G}

/-- The identity of an object is a sum of endomorphisms through objects `S j` each of which is a
simple object of degree `g` or an object of another degree. -/
private theorem exists_sum_eq_id
    (hdec : ∀ V : C, ∃ (n : ℕ) (d : Fin n → G) (W : Fin n → C) (b : Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 (d i) (W i))
    (hss : ∀ V : C, 𝒞 g V → ∃ (n : ℕ) (W : Fin n → C) (b : Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 g (W i) ∧ ModifiedTrace.IsSimple k (W i)) (E : C) :
    ∃ (J : Type) (_ : Fintype J) (S : J → C) (p : ∀ j, E ⟶ S j) (i : ∀ j, S j ⟶ E),
      (∀ j, (𝒞 g (S j) ∧ ModifiedTrace.IsSimple k (S j)) ∨ ∃ h, h ≠ g ∧ 𝒞 h (S j)) ∧
        ∑ j, p j ≫ i j = 𝟙 E := by
  obtain ⟨n, d, W, b, rfl, ⟨hb⟩, hW⟩ := hdec E
  have h : ∀ a, ∃ (m : ℕ) (S : Fin m → C) (p : ∀ j, W a ⟶ S j) (i : ∀ j, S j ⟶ W a),
      (∀ j, (𝒞 g (S j) ∧ ModifiedTrace.IsSimple k (S j)) ∨ ∃ h, h ≠ g ∧ 𝒞 h (S j)) ∧
        ∑ j, p j ≫ i j = 𝟙 (W a) := by
    intro a
    by_cases ha : d a = g
    · obtain ⟨m, S, c, hc, ⟨hc'⟩, hS⟩ := hss (W a) (ha ▸ hW a)
      refine ⟨m, S, fun j => eqToHom hc.symm ≫ c.π j, fun j => c.ι j ≫ eqToHom hc,
        fun j => Or.inl (hS j), ?_⟩
      have h1 := congrArg (fun f => eqToHom hc.symm ≫ f ≫ eqToHom hc) (IsBilimit.total hc')
      simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h1
    · exact ⟨1, fun _ => W a, fun _ => 𝟙 _, fun _ => 𝟙 _, fun _ => Or.inr ⟨d a, ha, hW a⟩, by simp⟩
  choose m S p i hS hsum using h
  refine ⟨Σ a, Fin (m a), inferInstance, fun x => S x.1 x.2, fun x => b.π x.1 ≫ p x.1 x.2,
    fun x => i x.1 x.2 ≫ b.ι x.1, fun x => hS x.1 x.2, ?_⟩
  rw [Fintype.sum_sigma, ← IsBilimit.total hb]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := congrArg (fun f => b.π a ≫ f ≫ b.ι a) (hsum a)
  simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h1

/-- The simple objects of a semisimple degree are projective: if every object is a finite direct
sum of homogeneous objects, objects of different degrees have no morphisms between them but zero,
and the objects of degree `g` are finite direct sums of simple ones, with no morphisms but zero
between those that are not isomorphic, then a simple object of degree `g` is projective. -/
theorem projective_of_semisimple
    (hgr : ∀ {g h : G} {V W : C}, 𝒞 g V → 𝒞 h W → g ≠ h → ∀ f : V ⟶ W, f = 0)
    (hdec : ∀ V : C, ∃ (n : ℕ) (d : Fin n → G) (W : Fin n → C) (b : Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 (d i) (W i))
    (hss : (∀ V : C, 𝒞 g V → ∃ (n : ℕ) (W : Fin n → C) (b : Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 g (W i) ∧ ModifiedTrace.IsSimple k (W i)) ∧
      ∀ V W : C, 𝒞 g V → 𝒞 g W → ModifiedTrace.IsSimple k V → ModifiedTrace.IsSimple k W →
        IsEmpty (V ≅ W) → ∀ f : V ⟶ W, f = 0) {V : C} (hV : 𝒞 g V)
    (hs : ModifiedTrace.IsSimple k V) : Projective V := by
  classical
  -- `V` has non-zero morphisms to and from the pieces isomorphic to it only
  have hne : ∀ S : C, ((𝒞 g S ∧ ModifiedTrace.IsSimple k S) ∨ ∃ h, h ≠ g ∧ 𝒞 h S) →
      ¬ Nonempty (V ≅ S) → (∀ f : V ⟶ S, f = 0) ∧ ∀ f : S ⟶ V, f = 0 := by
    rintro S (⟨hg, hS⟩ | ⟨h, hh, hS⟩) hiso
    · exact ⟨hss.2 V S hV hg hs hS (not_nonempty_iff.1 hiso),
        hss.2 S V hg hV hS hs ⟨fun e => hiso ⟨e.symm⟩⟩⟩
    · exact ⟨hgr hV hS hh.symm, hgr hS hV hh⟩
  refine ⟨fun {E F} f e he => ?_⟩
  by_contra hf
  -- a linear form on the morphisms `V ⟶ F` that is zero on those through `e`, and not on `f`
  obtain ⟨φ, hφf, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := LinearMap.range (Linear.rightComp k V e)) (x := f)
    (fun ⟨u, hu⟩ => hf ⟨u, hu⟩) inferInstance
  have hφ' : ∀ u : V ⟶ E, φ (u ≫ e) = 0 := fun u => by
    have h := Submodule.mem_map_of_mem (f := φ)
      (LinearMap.mem_range_self (Linear.rightComp k V e) u)
    rwa [hφ, Submodule.mem_bot] at h
  -- it is the composition with a morphism `q : F ⟶ V`
  obtain ⟨q, hq⟩ : ∃ q : F ⟶ V, ∀ u : V ⟶ F, u ≫ q = φ u • 𝟙 V := by
    obtain ⟨J, _, S, p, i, hS, hsum⟩ := exists_sum_eq_id hdec hss.1 F
    refine ⟨∑ j, if h : Nonempty (V ≅ S j) then φ (h.some.hom ≫ i j) • (p j ≫ h.some.inv) else 0,
      fun u => ?_⟩
    have hu : u = ∑ j, (u ≫ p j) ≫ i j := by
      simp only [Category.assoc]
      rw [← Preadditive.comp_sum, hsum, Category.comp_id]
    conv_rhs => rw [hu, map_sum, Finset.sum_smul]
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · obtain ⟨c, hc⟩ := hs.2 (u ≫ p j ≫ h.some.inv)
      have hc' : u ≫ p j = c • h.some.hom := by
        have h1 := congrArg (· ≫ h.some.hom) hc
        simpa using h1.symm
      have hc'' : u ≫ p j ≫ h.some.inv = c • 𝟙 V := hc.symm
      rw [Linear.comp_smul, hc'', hc', Linear.smul_comp, map_smul, smul_smul, smul_eq_mul, mul_comm]
    · rw [comp_zero, (hne (S j) (hS j) h).1 (u ≫ p j), zero_comp, map_zero, zero_smul]
  -- `e ≫ q` is zero, since it is so on every morphism out of `V`
  have heq : e ≫ q = 0 := by
    obtain ⟨J, _, S, p, i, hS, hsum⟩ := exists_sum_eq_id hdec hss.1 E
    rw [← Category.id_comp (e ≫ q), ← hsum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Category.assoc]
    by_cases h : Nonempty (V ≅ S j)
    · obtain ⟨a⟩ := h
      have h1 : a.hom ≫ i j ≫ e ≫ q = 0 := by
        have h2 := hq ((a.hom ≫ i j) ≫ e)
        rw [hφ', zero_smul] at h2
        simpa using h2
      rw [← Iso.inv_hom_id_assoc a (i j ≫ e ≫ q), h1, comp_zero, comp_zero]
    · rw [(hne (S j) (hS j) h).2 (i j ≫ e ≫ q), comp_zero]
  have hq0 : q = 0 := (cancel_epi e).1 (heq.trans comp_zero.symm)
  refine hφf (hs.1 ?_)
  have h1 := hq f
  rw [hq0, comp_zero] at h1
  simpa using h1.symm

end Semisimple

section Ideal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An ideal of a monoidal category with duals that holds an object `V` whose evaluation
`V^* ⊗ V ⟶ 𝟙` is an epimorphism contains every projective object `P`: the epimorphism
`(V^* ⊗ V) ⊗ P ⟶ P` splits. -/
theorem mem_of_projective {A : ObjectProperty C} (hA : ModifiedTrace.IsIdeal A) {V : C} (hV : A V)
    (he : Epi (ε_ V Vᘁ)) {P : C} (hP : Projective P) : A P := by
  have := TensorCat.epi_whiskerRight_of_exactPairing P Pᘁ (ε_ V Vᘁ)
  have hepi : Epi (ε_ V Vᘁ ▷ P ≫ (λ_ P).hom) := inferInstance
  have := hA.1
  exact ObjectProperty.prop_of_retract A
    ⟨Projective.factorThru (𝟙 P) (ε_ V Vᘁ ▷ P ≫ (λ_ P).hom), ε_ V Vᘁ ▷ P ≫ (λ_ P).hom,
      Projective.factorThru_comp _ _⟩
    (hA.2 _ P (hA.2 V Vᘁ hV).2).1

end Ideal

end RelativeModular
