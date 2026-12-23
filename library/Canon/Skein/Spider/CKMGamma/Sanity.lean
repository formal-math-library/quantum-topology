/-
Tests of the functors that read SL(n) webs in quantum exterior powers.
-/
import Canon.Skein.Spider.CKMGamma
import Canon.Lemmas.FurtherTheory.CKMSemilinear
import Canon.Lemmas.WebCategory.CKM.ModelGamma
import Canon.Lemmas.WebCategory.CKM.RealizedWords
import Canon.Lemmas.QuantumGroup.ExteriorPowerHom
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.QuantumGroup.GenericParameterFact
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NormNum

/-!
# Tests of functors of CKM type

The objects of `Rep(SL_n)`, and what the values on generators force: dimensions, non-zero tags,
the bigon, and the loop of the standard strand of two colours; no choice changes the values of
closed webs.
-/

namespace Skein.CKM.Sanity

open CategoryTheory MonoidalCategory QuantumGroup
open scoped TensorProduct

noncomputable section

variable {K : Type} [Field K] (n : ℕ) (q : Kˣ) [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The representations that the spider is compared with. -/
abbrev Rep :=
  Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n)))

/-- An upward strand stands for the exterior power, a downward one for its dual. -/
theorem strandRep_values (k : Label n) :
    strandRep n q (upward k) = exteriorPower n q k.1 ∧
      strandRep n q (downward k) = Hopf.FDRep.dual (exteriorPower n q k.1) :=
  ⟨if_pos rfl, if_neg (show (-1 : ℤˣ) ≠ 1 by decide)⟩

omit [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] in
/-- Isomorphic representations have one dimension. -/
theorem finrank_eq_of_iso {X Y : Rep n q} (e : X ≅ Y) :
    Module.finrank K X.V = Module.finrank K Y.V :=
  LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap e.hom.1 e.inv.1
    (congrArg Subtype.val e.inv_hom_id) (congrArg Subtype.val e.hom_inv_id))

/-- The dimension of an exterior power. -/
theorem finrank_exterior (k : ℕ) :
    Module.finrank K (exteriorPower n q k).V = n.choose k := by
  change Module.finrank K (exteriorPower.Subsets n k →₀ K) = _
  simp [exteriorPower.Subsets, Fintype.card_finset_len]

/-- The exterior powers of the labels belong to `Rep(SL_n)`. -/
theorem repSLn_exteriorPower (k : Label n) : repSLn n q (exteriorPower n q k.1) :=
  ⟨[upward k], ⟨(ρ_ _).symm ≪≫
    (whiskerRightIso (eqToIso (strandRep_values n q k).1.symm) (𝟙_ (Rep n q)))⟩⟩

/-- A tensor word of a concatenation is the product of the tensor words. -/
theorem tensorWord_append (s t : List (signature n).Colour) :
    Nonempty (tensorWord (strandRep n q) (s ++ t) ≅
      tensorWord (strandRep n q) s ⊗ tensorWord (strandRep n q) t) := by
  induction s with
  | nil => exact ⟨(λ_ _).symm⟩
  | cons c s ih =>
    obtain ⟨e⟩ := ih
    exact ⟨whiskerLeftIso (strandRep n q c) e ≪≫ (α_ _ _ _).symm⟩

/-- `Rep(SL_n)` is closed under tensor products. -/
theorem repSLn_tensor {X Y : Rep n q} (hX : repSLn n q X) (hY : repSLn n q Y) :
    repSLn n q (X ⊗ Y) := by
  obtain ⟨s, ⟨e⟩⟩ := hX
  obtain ⟨t, ⟨f⟩⟩ := hY
  obtain ⟨g⟩ := tensorWord_append n q s t
  exact ⟨s ++ t, ⟨(e ⊗ᵢ f) ≪≫ g.symm⟩⟩

/-- The dual of the `(n - k)`-th exterior power is the `k`-th one. -/
theorem exteriorPower_iso_dual (k : Label n) :
    Nonempty (exteriorPower n q k.1 ≅ Hopf.FDRep.dual (exteriorPower n q k.compl.1)) := by
  have hk : k.1 + k.compl.1 = n := Nat.add_sub_cancel' k.2.2.le
  let f : exteriorPower n q k.1 ⟶ Hopf.FDRep.dual (exteriorPower n q k.compl.1) :=
    ⟨exteriorPower.complementPairing q k.1 k.compl.1,
      exteriorPower.isRepHom_complementPairing k.1 k.compl.1 q hk⟩
  have hf : Function.Injective (exteriorPower.complementPairing (n := n) q k.1 k.compl.1) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => Finsupp.ext fun S => ?_
    let T : exteriorPower.Subsets n k.compl.1 :=
      ⟨S.1ᶜ, by rw [Finset.card_compl, S.2, Fintype.card_fin]; rfl⟩
    have h := LinearMap.congr_fun hx (Finsupp.single T 1)
    rw [exteriorPower.complementPairing, Finsupp.linearCombination_apply, Finsupp.sum,
      LinearMap.sum_apply, Finset.sum_eq_single S] at h
    · simpa [T, disjoint_compl_right] using h
    · intro U _ hU
      rw [LinearMap.smul_apply, Finsupp.linearCombination_single, one_smul, if_neg, smul_zero]
      intro hd
      refine hU (Subtype.ext (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [U.2, S.2])))
      simpa [T] using Finset.disjoint_left.1 hd hx
    · intro hS
      simp [Finsupp.notMem_support_iff.1 hS]
  have hb : Function.Bijective f.1 := by
    refine ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hf⟩
    change _ = Module.finrank K (Module.Dual K (exteriorPower n q k.compl.1).V)
    rw [Subspace.dual_finrank_eq, finrank_exterior, finrank_exterior]
    exact (Nat.choose_symm k.2.2.le).symm
  have := Hopf.FDRep.isIso_of_bijective f hb
  exact ⟨asIso f⟩

/-- Every member is a tensor word of exterior powers alone, as in the source. -/
theorem repSLn_iff (X : Rep n q) :
    repSLn n q X ↔ isTensorWord (fun k : Label n => exteriorPower n q k.1) X := by
  have hc : ∀ c : (signature n).Colour, ∃ k : Label n,
      Nonempty (strandRep n q c ≅ exteriorPower n q k.1) := fun ⟨k, e⟩ => by
    rcases Int.units_eq_one_or e with rfl | rfl
    · exact ⟨k, ⟨eqToIso (strandRep_values n q k).1⟩⟩
    · obtain ⟨f⟩ := exteriorPower_iso_dual n q k.compl
      rw [Label.compl_compl] at f
      exact ⟨k.compl, ⟨eqToIso (strandRep_values n q k).2 ≪≫ f.symm⟩⟩
  constructor
  · rintro ⟨s, ⟨e⟩⟩
    refine ⟨s.map fun c => (hc c).choose, ⟨e ≪≫ ?_⟩⟩
    clear e
    induction s with
    | nil => exact Iso.refl _
    | cons c s ih => exact (hc c).choose_spec.some ⊗ᵢ ih
  · rintro ⟨s, ⟨e⟩⟩
    refine ⟨s.map upward, ⟨e ≪≫ ?_⟩⟩
    clear e
    induction s with
    | nil => exact Iso.refl _
    | cons c s ih => exact eqToIso (strandRep_values n q c).1.symm ⊗ᵢ ih

/-- The trivial representation belongs to `Rep(SL_n)`. -/
theorem repSLn_unit : repSLn n q (𝟙_ (Rep n q)) :=
  ⟨[], ⟨Iso.refl _⟩⟩

/-- A tensor word of strands is not zero. -/
theorem finrank_tensorWord_pos (s : List (signature n).Colour) :
    0 < Module.finrank K (tensorWord (strandRep n q) s).V := by
  induction s with
  | nil =>
    change 0 < Module.finrank K K
    simp
  | cons c s ih =>
    change 0 < Module.finrank K ((strandRep n q c).V ⊗[K] (tensorWord (strandRep n q) s).V)
    rw [Module.finrank_tensorProduct]
    refine Nat.mul_pos ?_ ih
    obtain ⟨k, e⟩ := c
    rcases Int.units_eq_one_or e with rfl | rfl
    · rw [(strandRep_values n q k).1, finrank_exterior]
      exact Nat.choose_pos k.2.2.le
    · rw [(strandRep_values n q k).2]
      change 0 < Module.finrank K (Module.Dual K (exteriorPower n q k.1).V)
      rw [Subspace.dual_finrank_eq, finrank_exterior]
      exact Nat.choose_pos k.2.2.le

/-- The zero representation in degree `n + 1` does not belong to `Rep(SL_n)`. -/
theorem not_repSLn_zero : ¬ repSLn n q (exteriorPower n q (n + 1)) := fun ⟨s, ⟨e⟩⟩ => by
  have h := finrank_eq_of_iso n q e
  rw [finrank_exterior, Nat.choose_succ_self] at h
  exact (finrank_tensorWord_pos n q s).ne h

variable {n q}

/-- For any number of colours and any parameter that is not a root of unity some functor is of
CKM type: the values on the generators respect the relations. -/
theorem nonempty_gammaFunctor {L : Type} [Field L] (n : ℕ) (t : Lˣ)
    [Fact (∀ m : ℕ, m ≠ 0 → t ^ m ≠ 1)] : Nonempty (GammaFunctor n t) :=
  ⟨modelGamma t⟩

/-- For any number of colours and a generic parameter some functor is of CKM type. -/
theorem nonempty_gammaFunctor_generic (n : ℕ) :
    Nonempty (GammaFunctor n (genericParameter ℂ)) :=
  ⟨modelGamma (genericParameter ℂ)⟩

/-- Three colours: the strand `1` has three dimensions, so it is not sent to the unit. -/
theorem not_map_to_unit (Γ : GammaFunctor 3 q)
    (k : Label 3) : IsEmpty (Γ.functor.obj (Spider.up q k) ≅ 𝟙_ (Rep 3 q)) :=
  ⟨fun e => by
    have h := finrank_eq_of_iso 3 q ((Γ.upIso k).symm ≪≫ e)
    rw [finrank_exterior] at h
    change Nat.choose 3 k.1 = Module.finrank K K at h
    rw [Module.finrank_self] at h
    obtain ⟨j, h0, h3⟩ := k
    interval_cases j <;> simp_all [Nat.choose]⟩

/-- A tag is not sent to zero. -/
theorem map_tag_ne_zero (Γ : GammaFunctor n q) (k : Label n) :
    Γ.functor.map (Spider.tagHom q k) ≠ 0 := fun h => by
  have e := Γ.map_tag k
  rw [h, Limits.zero_comp, Limits.comp_zero] at e
  have hS : (Finset.univ.filter fun i : Fin n => i.1 < k.1).card = k.1 := by
    rw [Fin.card_filter_val_lt]
    exact min_eq_right k.2.2.le
  set S : Finset (Fin n) := Finset.univ.filter fun i => i.1 < k.1
  have hC : Sᶜ.card = k.compl.1 := by
    rw [Finset.card_compl, Fintype.card_fin, hS]; rfl
  have e' := LinearMap.congr_fun (LinearMap.congr_fun e (Finsupp.single ⟨S, hS⟩ 1))
    (Finsupp.single ⟨Sᶜ, hC⟩ 1)
  rw [exteriorPower.complementPairing] at e'
  erw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul,
    if_pos (show Disjoint S Sᶜ from disjoint_compl_right)] at e'
  exact pow_ne_zero _ (neg_ne_zero.2 q.ne_zero) e'.symm

open PresentedBicategory PlanarWebSignature in
/-- The tag with the distinguished side on the right is sent to the pairing of complementary
degrees times `(-1)^(k(n-k))`. -/
theorem map_tagRight (Γ : GammaFunctor n q) (k : Label n) :
    ((Γ.upIso k).inv ≫ Γ.functor.map (Y := Spider.down q k.compl)
        (PlanarWebCategory.homMk (tagWebRight K k) (tagWebRight_mem K k)) ≫
          (Γ.downIso k.compl).hom).1 =
      (-1 : K) ^ (k.1 * (n - k.1)) • exteriorPower.complementPairing q k.1 k.compl.1 := by
  have key (t : Spider.up q k ⟶ Spider.down q k.compl)
      (ht : Spider.tagHom q k = (-1 : K) ^ (k.1 * (n - k.1)) • t) :
      ((Γ.upIso k).inv ≫ Γ.functor.map t ≫ (Γ.downIso k.compl).hom).1 =
        (-1 : K) ^ (k.1 * (n - k.1)) • exteriorPower.complementPairing q k.1 k.compl.1 := by
    rw [← Γ.map_tag k, ht, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
    exact ((smul_smul _ _ _).trans (by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul])).symm
  exact key _ ((Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem
    (R := PlanarWebCategory.allRelations (relations n q)) (Or.inr (Or.inl (.switchTag k)))
    (sub_mem (mul_mem_cells (layer_mem _ _ _ rfl rfl) (layer_mem _ _ _ rfl rfl))
      (Submodule.smul_mem _ _ (tagWebRight_mem K k))))).trans (Hom₂.mk_smul _ _))

/-- A functor of CKM type sends a split followed by a merge to the comultiplication followed by
the wedge. -/
theorem map_split_merge (Γ : GammaFunctor n q) (k l : Label n) (h : k.1 + l.1 < n) :
    ((Γ.upIso (k.add l h)).inv ≫
        Γ.functor.map (Spider.splitHom q k l h ≫ Spider.mergeHom q k l h) ≫
          (Γ.upIso (k.add l h)).hom).1 =
      exteriorPower.wedge q k.1 l.1 ∘ₗ exteriorPower.comultiply q k.1 l.1 := by
  rw [← Γ.map_merge k l h, ← Γ.map_split k l h]
  refine Eq.trans (congrArg Subtype.val ?_) (Hopf.FDRep.comp_val _ _)
  simp [Functor.map_comp, tensorHom_comp_tensorHom_assoc]

/-- The bigon of two strands of colour `1` among three colours has the value `[2] = q + q⁻¹` that
the relation of the spider asks for. -/
theorem map_bigon (Γ : GammaFunctor 3 q) :
    let one : Label 3 := ⟨1, by omega, by omega⟩
    ((Γ.upIso (one.add one (by decide))).inv ≫
        Γ.functor.map (Spider.splitHom q one one (by decide) ≫
          Spider.mergeHom q one one (by decide)) ≫
          (Γ.upIso (one.add one (by decide))).hom).1 (Finsupp.single ⟨{0, 2}, by decide⟩ 1) =
      Finsupp.single ⟨{0, 2}, by decide⟩ ((q : K) + ((q⁻¹ : Kˣ) : K)) := by
  intro one
  rw [map_split_merge Γ one one (by decide)]
  have hu : (Finset.univ : Finset (exteriorPower.Subsets 3 1)) =
      {⟨{0}, by decide⟩, ⟨{1}, by decide⟩, ⟨{2}, by decide⟩} := by
    decide
  change exteriorPower.wedge q 1 1 (exteriorPower.comultiply q 1 1 _) = _
  erw [exteriorPower.comultiply, Finsupp.linearCombination_single, one_smul, hu,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    dif_pos (show ({0} : Finset (Fin 3)) ⊆ {0, 2} by decide),
    dif_neg (show ¬({1} : Finset (Fin 3)) ⊆ {0, 2} by decide),
    dif_pos (show ({2} : Finset (Fin 3)) ⊆ {0, 2} by decide)]
  simp only [zero_add, smul_add, map_add, map_smul, exteriorPower.wedge, TensorProduct.lift.tmul,
    Finsupp.linearCombination_single, one_smul]
  rw [dif_pos (show Disjoint ({0} : Finset (Fin 3)) ({0, 2} \ {0}) by decide),
    dif_pos (show Disjoint ({2} : Finset (Fin 3)) ({0, 2} \ {2}) by decide)]
  simp only [Finsupp.smul_single, smul_eq_mul, Units.val_inv_eq_inv_val,
    show ExteriorWebs.cross (({0, 2} : Finset (Fin 3)) \ {0}) {0} = 0 by decide,
    show ExteriorWebs.cross ({0} : Finset (Fin 3)) ({0, 2} \ {0}) = 1 by decide,
    show ExteriorWebs.cross (({0, 2} : Finset (Fin 3)) \ {2}) {2} = 1 by decide,
    show ExteriorWebs.cross ({2} : Finset (Fin 3)) ({0, 2} \ {2}) = 0 by decide]
  norm_num
  rfl

variable (n q) in
/-- The trivial action on `K^m`. -/
def trivialRep (m : ℕ) : Rep n q where
  V := Fin m → K
  ρ := (Algebra.ofId K (Module.End K (Fin m → K))).comp
    (Bialgebra.counitAlgHom K (Uq K q (RootDatum.rootLattice (glCartan n))))

/-- Two colours: the trivial action on `K^3` is not zero, and yet is outside `Rep(SL_2)`, where
every dimension is a power of two. -/
theorem not_repSLn_trivial : ¬ repSLn 2 q (trivialRep 2 q 3) := fun ⟨s, ⟨e⟩⟩ => by
  have h := finrank_eq_of_iso 2 q e
  have hs : Module.finrank K (tensorWord (strandRep 2 q) s).V = 2 ^ s.length := by
    clear e h
    induction s with
    | nil => exact Module.finrank_self K
    | cons c s ih =>
      change Module.finrank K ((strandRep 2 q c).V ⊗[K] (tensorWord (strandRep 2 q) s).V) = _
      rw [Module.finrank_tensorProduct, ih, List.length_cons, pow_succ']
      obtain ⟨⟨j, hj, hj'⟩, u⟩ := c
      obtain rfl : j = 1 := by omega
      congr 1
      rcases Int.units_eq_one_or u with rfl | rfl
      · rw [(strandRep_values 2 q ⟨1, hj, hj'⟩).1]
        exact finrank_exterior 2 q 1
      · rw [(strandRep_values 2 q ⟨1, hj, hj'⟩).2]
        exact (Subspace.dual_finrank_eq).trans (finrank_exterior 2 q 1)
  have h3 : Module.finrank K (trivialRep 2 q 3).V = 3 := Module.finrank_fin_fun K
  rw [h3, hs] at h
  revert h
  cases s.length with
  | zero => norm_num
  | succ j => exact fun h => by rw [pow_succ] at h; omega

/-- The coevaluation element of the space of a degree, on its basis. -/
theorem coevaluation_subsets (k : ℕ) :
    coevaluation K (exteriorPower.Subsets n k →₀ K) 1 =
      ∑ S : exteriorPower.Subsets n k, Finsupp.single S 1 ⊗ₜ[K] Finsupp.lapply S := by
  apply LinearMap.tensorDualToEnd_injective
  rw [LinearMap.tensorDualToEnd_coevaluation, map_sum]
  refine LinearMap.ext fun x => ?_
  simp [LinearMap.tensorDualToEnd_tmul, Finsupp.univ_sum_single]

/-- A functor of CKM type gives the loop of two colours the value `q + q⁻¹` of the relation. -/
theorem map_loop (Γ : GammaFunctor 2 q) (k : Label 2) :
    (Functor.LaxMonoidal.ε Γ.functor ≫ Γ.functor.map (Spider.cupUp q k ≫ Spider.capUp q k) ≫
        Functor.OplaxMonoidal.η Γ.functor).1 (1 : K) = (q : K) + ((q⁻¹ : Kˣ) : K) := by
  have key : Functor.LaxMonoidal.ε Γ.functor ≫
      Γ.functor.map (Spider.cupUp q k ≫ Spider.capUp q k) ≫ Functor.OplaxMonoidal.η Γ.functor =
      η_ (exteriorPower 2 q k.1) (exteriorPower 2 q k.1)ᘁ ≫
        (((Γ.upIso k).inv ⊗ₘ (Γ.downIso k).inv) ≫ Functor.LaxMonoidal.μ Γ.functor _ _ ≫
          Γ.functor.map (Spider.capUp q k) ≫ Functor.OplaxMonoidal.η Γ.functor) := by
    rw [← Γ.map_cupUp k]
    simp [Functor.map_comp, tensorHom_comp_tensorHom_assoc]
  rw [key]
  change ((((Γ.upIso k).inv ⊗ₘ (Γ.downIso k).inv) ≫ Functor.LaxMonoidal.μ Γ.functor _ _ ≫
      Γ.functor.map (Spider.capUp q k) ≫ Functor.OplaxMonoidal.η Γ.functor).1)
    (coevaluation K (exteriorPower.Subsets 2 k.1 →₀ K) 1) = _
  rw [Γ.map_capUp]
  erw [coevaluation_subsets]
  obtain ⟨j, h0, h2⟩ := k
  obtain rfl : j = 1 := by omega
  have hu : (Finset.univ : Finset (exteriorPower.Subsets 2 1)) =
      {⟨{0}, by decide⟩, ⟨{1}, by decide⟩} := by
    decide
  rw [hu, Finset.sum_pair (by simp [Subtype.ext_iff])]
  erw [map_add, exteriorPower.pivotPairing, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  simp only [one_smul, LinearMap.smul_apply, Module.Dual.eval_apply, Finsupp.lapply_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]
  simp only [exteriorPower.pivotValue,
    show ExteriorWebs.cross ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))ᶜ = 1 by decide,
    show ExteriorWebs.cross ({1} : Finset (Fin 2)) ({1} : Finset (Fin 2))ᶜ = 0 by decide]
  norm_num

/-- A closed web is a multiple of the empty one. -/
theorem exists_smul_id (hn : 0 < n) (f : 𝟙_ (Spider n q) ⟶ 𝟙_ (Spider n q)) :
    ∃ c : K, f = c • 𝟙 _ := by
  obtain rfl | hn' : n = 1 ∨ 1 < n := by omega
  · exact FurtherTheory.CKMSemilinear.exists_scalar _ _ f
  let F := (modelGamma (n := n) q).functor
  have : F.Faithful := faithful_of_realization (realization q) (eq_zero_of_zpow_eq_one q)
    (isRealizable_piece q) (modelRel q) hn'
  let g := Functor.LaxMonoidal.ε F ≫ F.map f ≫ Functor.OplaxMonoidal.η F
  have hg : g = g.1 (1 : K) • 𝟙 _ := Hopf.FDRep.hom_ext (LinearMap.ext_ring (mul_one _).symm)
  refine ⟨g.1 (1 : K), F.map_injective ?_⟩
  have h := congrArg (fun x => Functor.OplaxMonoidal.η F ≫ x ≫ Functor.LaxMonoidal.ε F) hg
  simpa [g] using h

/-- There is a functor of CKM type, and a closed web has the same value in all of them. -/
theorem exists_forall_closed_eq (hn : 0 < n) : ∃ Γ₀ : GammaFunctor n q,
    ∀ (Γ : GammaFunctor n q) (f : 𝟙_ (Spider n q) ⟶ 𝟙_ (Spider n q)),
      Functor.LaxMonoidal.ε Γ.functor ≫ Γ.functor.map f ≫ Functor.OplaxMonoidal.η Γ.functor =
        Functor.LaxMonoidal.ε Γ₀.functor ≫ Γ₀.functor.map f ≫
          Functor.OplaxMonoidal.η Γ₀.functor := by
  refine ⟨modelGamma q, fun Γ f => ?_⟩
  obtain ⟨c, rfl⟩ := exists_smul_id hn f
  simp

end

end Skein.CKM.Sanity
