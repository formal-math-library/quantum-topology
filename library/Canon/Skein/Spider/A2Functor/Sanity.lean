/-
Checks of the interpretations of the A2 spider.
-/
import Canon.Skein.Spider.A2Functor
import Canon.Lemmas.Skein.Spider.A2.Invariant
import Canon.Lemmas.Skein.Spider.A2.Realization
import Canon.QuantumGroup.GenericParameterFact
import Canon.Lemmas.WebCategory.Bends
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The interpretations of the A2 spider: an example and values

The quantum state sum is an interpretation at every parameter that is not a root of unity, hence
over `ℂ(q)`.  A sign `+` has a three-dimensional module of highest weight `(1, 0)` and a sign `-`
one of highest weight `(0, 1)`, so no interpretation exchanges the signs.  No cup is killed, and a
multiple of a circle goes to that multiple of `[3]`.
-/

namespace Skein.A2.FunctorSanity

open CategoryTheory MonoidalCategory QuantumGroup PresentedBicategory Skein PlanarWebSignature

noncomputable section

/-- Over `ℂ(q)` the spider has an interpretation. -/
theorem nonempty_spiderFunctor_generic : Nonempty (SpiderFunctor (genericParameter ℂ)) :=
  ⟨A2Layers.interpretation _⟩

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- Both signs have modules of dimension three. -/
theorem finrank_strandRep (e : signature.Colour) :
    Module.finrank K (strandRep q e).V = 3 := by
  have h : Module.finrank K (exteriorPower 3 q 1).V = 3 := by
    change Module.finrank K (exteriorPower.Subsets 3 1 →₀ K) = _
    simp [exteriorPower.Subsets, Fintype.card_finset_len]
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact (congrArg (fun M : Hopf.FDRep K _ => Module.finrank K M.V) (if_pos rfl)).trans h
  · exact (congrArg (fun M : Hopf.FDRep K _ => Module.finrank K M.V) (if_neg (by decide))).trans
      ((Subspace.dual_finrank_eq).trans h)

/-- A vector with the torus weight `(0, 1)` in the natural module is zero. -/
theorem eq_zero_of_weight (v : (exteriorPower 3 q 1).V)
    (h₀ : (exteriorPower 3 q 1).ρ (Uq.K K q _ (Finsupp.single 0 1)) v = v)
    (h₁ : (exteriorPower 3 q 1).ρ (Uq.K K q _ (Finsupp.single 1 1)) v = (q : K) • v) : v = 0 := by
  suffices key : ∀ v : (A2Layers.repOf q true).V,
      (A2Layers.repOf q true).ρ (Uq.K K q _ (Finsupp.single 0 1)) v = v →
      (A2Layers.repOf q true).ρ (Uq.K K q _ (Finsupp.single 1 1)) v = (q : K) • v → v = 0 from
    key v h₀ h₁
  clear h₀ h₁ v
  intro v h₀ h₁
  apply A2Layers.coordOf_injective q true
  have e₀ := (A2Layers.coordOf_rho q 0 true v).2.2.1
  have e₁ := (A2Layers.coordOf_rho q 1 true v).2.2.1
  erw [h₀] at e₀
  erw [h₁, map_smul] at e₁
  rw [map_zero]
  ext ⟨x, j⟩
  have hval : ∀ (i : Fin 2) (u : A2Layers.End →₀ K),
      A2Layers.endK q i 1 u (x, j) =
        (q : K) ^ A2Layers.comp i (A2Layers.weight (x, j)) * u (x, j) := fun i u => by
    rw [A2Layers.endK_apply, one_mul]
  have f₀ := DFunLike.congr_fun e₀ (x, j)
  have f₁ := DFunLike.congr_fun e₁ (x, j)
  rw [hval] at f₀ f₁
  by_contra hne
  cases x with
  | false =>
    have hs : A2Layers.coordOf q true v ∈
        Finsupp.supported K K {e : A2Layers.End | e.1 = true} := by
      rw [← A2Layers.range_coordOf q true]; exact LinearMap.mem_range_self _ v
    exact hne (by simpa using (Finsupp.mem_supported' K _).1 hs (false, j) (by simp))
  | true =>
    have g₀ := mul_right_cancel₀ hne ((one_mul _).trans f₀)
    have g₁ := mul_right_cancel₀ hne f₁
    have q2 : q ^ 2 ≠ 1 := hq.out 2 two_ne_zero
    have q1 : q ≠ 1 := fun h => q2 (by simp [h])
    fin_cases j <;> simp [A2Layers.comp, A2Layers.weight, q1] at g₀ g₁
    exact q2 (by rw [pow_two]; exact eq_inv_iff_mul_eq_one.1 (Units.ext (by simpa using g₁)))

/-- The module of `-` has a non-zero vector of weight `(0, 1)`. -/
theorem exists_weight_neg :
    ∃ v : (strandRep q (-1)).V, v ≠ 0 ∧
      (strandRep q (-1)).ρ (Uq.K K q _ (Finsupp.single 0 1)) v = v ∧
        (strandRep q (-1)).ρ (Uq.K K q _ (Finsupp.single 1 1)) v = (q : K) • v := by
  rw [← A2Layers.repOf_upOf q (-1)]
  change ∃ v : (A2Layers.repOf q false).V, v ≠ 0 ∧ _
  obtain ⟨φ, hφ⟩ : Finsupp.single ((false, 0) : A2Layers.End) (1 : K) ∈
      LinearMap.range (A2Layers.coordOf q false) := by
    rw [A2Layers.range_coordOf]
    exact Finsupp.single_mem_supported K _ (by simp)
  refine ⟨φ, fun h => ?_, ?_, ?_⟩
  · rw [h, map_zero] at hφ
    exact one_ne_zero (Finsupp.single_eq_zero.1 hφ.symm)
  · refine A2Layers.coordOf_injective q false ?_
    refine (A2Layers.coordOf_rho q 0 false φ).2.2.1.trans ?_
    erw [hφ]
    simp [A2Layers.endK, A2Layers.comp, A2Layers.weight]
  · refine A2Layers.coordOf_injective q false ?_
    refine (A2Layers.coordOf_rho q 1 false φ).2.2.1.trans ?_
    erw [map_smul, hφ]
    simp [A2Layers.endK, A2Layers.comp, A2Layers.weight]

/-- The modules of the two signs are not isomorphic. -/
theorem isEmpty_strandRep_iso : IsEmpty (strandRep q 1 ≅ strandRep q (-1)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨v, hv, h₀, h₁⟩ := exists_weight_neg q
  have hint : ∀ a x, e.inv.1 ((strandRep q (-1)).ρ a x) = (strandRep q 1).ρ a (e.inv.1 x) :=
    fun a x => LinearMap.congr_fun (e.inv.2 a) x
  have hz : e.inv.1 v = 0 := by
    refine eq_zero_of_weight q (e.inv.1 v) ?_ ?_
    · exact (hint _ v).symm.trans (congrArg e.inv.1 h₀)
    · exact (hint _ v).symm.trans ((congrArg e.inv.1 h₁).trans (e.inv.1.map_smul _ v))
  refine hv ?_
  have := DFunLike.congr_fun (congrArg Subtype.val e.inv_hom_id) v
  exact this.symm.trans ((congrArg e.hom.1 hz).trans (map_zero _))

variable {q}

/-- Isomorphic representations have the same dimension. -/
theorem finrank_eq_of_iso {A : Type} [Ring A] [Algebra K A] {M N : Hopf.FDRep K A} (e : M ≅ N) :
    Module.finrank K M.V = Module.finrank K N.V :=
  LinearEquiv.finrank_eq
    { e.hom.1 with
      invFun := e.inv.1
      left_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val e.hom_inv_id) x
      right_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val e.inv_hom_id) x }

/-- A sign gets dimension `3` and two signs `9`. -/
theorem finrank_obj (Φ : SpiderFunctor q) (e : signature.Colour) :
    Module.finrank K (Φ.functor.obj ⟨[e]⟩).V = 3 ∧
      Module.finrank K (Φ.functor.obj ⟨[e, -e]⟩).V = 9 := by
  refine ⟨(finrank_eq_of_iso (Φ.strandIso e)).trans (finrank_strandRep q e), ?_⟩
  refine (finrank_eq_of_iso (PlanarWebCategory.wordIso Φ.functor Φ.strandIso [e, -e])).trans ?_
  change Module.finrank K
    (TensorProduct K (strandRep q e).V (TensorProduct K (strandRep q (-e)).V K)) = 9
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_self,
    finrank_strandRep, finrank_strandRep]

/-- No interpretation gives `-` the module of `+`. -/
theorem isEmpty_neg_iso (Φ : SpiderFunctor q) :
    IsEmpty (Φ.functor.obj ⟨[-1]⟩ ≅ exteriorPower 3 q 1) :=
  ⟨fun e => (isEmpty_strandRep_iso q).false
    (eqToIso (if_pos rfl) ≪≫ e.symm ≪≫ Φ.strandIso (-1))⟩

/-- No cup goes to zero. -/
theorem map_cup_ne_zero (Φ : SpiderFunctor q) (c : signature.Colour) :
    Φ.functor.map (PlanarWebCategory.cup (relations q) c) ≠ 0 := by
  intro h
  let X : Spider q := PlanarWebCategory.ofColour (relations q) c
  let X' : Spider q := PlanarWebCategory.ofColour (relations q) (signature.dual c)
  have hcup : Φ.functor.map (PlanarWebCategory.cup (relations q) c ▷ X) = 0 := by
    rw [Functor.Monoidal.map_whiskerRight, h]
    simp
  have hzero : (𝟙 (Φ.functor.obj X)) = 0 := by
    have key : 𝟙 X = (λ_ X).inv ≫ PlanarWebCategory.cup (relations q) c ▷ X ≫
        PlanarWebCategory.homMk (s := (X ⊗ X') ⊗ X) (t := X)
          (layer K [c] (.cap (signature.dual c)) [])
          (PlanarWebCategory.layer_mem_webSpan
            (by simp [X, X', PlanarWebCategory.ofColour, Piece.dom])
            (by simp [X, PlanarWebCategory.ofColour, Piece.cod])) := by
      symm
      refine Eq.trans ?_ (PlanarWebCategory.diagEq_zigzagLeft (relations q) c).mk_eq
      rw [show (λ_ X).inv = eqToHom (congrArg PlanarWebCategory.mk (List.nil_append X.word)).symm
        from rfl, PlanarWebCategory.eqToHom_eq_homMk]
      exact Hom₂.mk_congr (by simp [layer, whisk_ι, X, PlanarWebCategory.ofColour])
    rw [← Φ.functor.map_id, key, Functor.map_comp, Functor.map_comp, hcup]
    simp
  have h0 : Module.finrank K (Φ.functor.obj X).V = 0 := by
    have : Subsingleton (Φ.functor.obj X).V :=
      subsingleton_of_forall_eq 0 fun x => DFunLike.congr_fun (congrArg Subtype.val hzero) x
    exact Module.finrank_zero_of_subsingleton
  exact absurd (h0.symm.trans (finrank_obj Φ c).1) (by norm_num)

/-- The circle, of either orientation, goes to `[3]`, and a multiple of it to that multiple: an
interpretation takes combinations of closed webs to their values. -/
theorem map_smul_loop (Φ : SpiderFunctor q) (e : signature.Colour) (r : K) :
    Φ.functor.map (r • (PlanarWebCategory.cup (relations q) e ≫
        PlanarWebCategory.cap (relations q) e)) =
      (r * qInt q 3) • 𝟙 (Φ.functor.obj (𝟙_ (Spider q))) := by
  have h : PlanarWebCategory.cup (relations q) e ≫ PlanarWebCategory.cap (relations q) e =
      qInt q 3 • 𝟙 (𝟙_ (Spider q)) := by
    refine Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem (Or.inr ?_) ?_)
    · simpa [relations, loopLayers, layerProd, layer] using Relation.loop (v := q) e
    · exact sub_mem (mul_mem_cells (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)
        (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)) (Submodule.smul_mem _ _ (one_mem_cells () _))
  rw [h, smul_smul, Functor.map_smul, CategoryTheory.Functor.map_id]

end

end Skein.A2.FunctorSanity
