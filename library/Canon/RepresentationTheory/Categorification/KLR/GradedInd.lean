import Canon.RepresentationTheory.Categorification.KLR.GradedInd.Grading


noncomputable section

open CategoryTheory QuiverHecke TensorProduct

universe v

namespace SimpleGraph

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k]

variable (G k) in
theorem indGradingInternal : G.IndGradingInternal.{v} k :=
  indGradingInternal_of_hullGraded G k (G.hullGraded k)

namespace KlrParabolicInclusion

variable {ν ν' μ : I →₀ ℕ} {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)

theorem klrUnit_mul_toHom_one : G.klrUnit k μ * ι.toHom 1 = ι.toHom 1 := by
  classical
  have hd : ν.degree + ν'.degree = μ.degree := by rw [← h, map_add]
  rw [Algebra.TensorProduct.one_def, ι.map_unit_left, ι.map_unit_right, klrUnit_eq_sum G k ν,
    klrUnit_eq_sum G k ν', TensorProduct.sum_tmul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [TensorProduct.tmul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' := (KLR.seq_finite _ ν).mem_toFinset.1 hi
  have hj' := (KLR.seq_finite _ ν').mem_toFinset.1 hj
  rw [ι.map_sideLeft (.idem i) j hi' hj']
  refine (klrUnit_mul_gen_idem (Fin.append i j ∘ Fin.cast hd.symm)).trans (if_pos ?_)
  have hi'' : Finset.univ.val.map i = Finsupp.toMultiset ν := hi'
  have hj'' : Finset.univ.val.map j = Finsupp.toMultiset ν' := hj'
  change Finset.univ.val.map _ = _
  rw [Fin.univ_val_map] at hi'' hj'' ⊢
  rw [← show Finsupp.toMultiset (ν + ν') = Finsupp.toMultiset μ by rw [h], map_add, ← hi'',
    ← hj'', Multiset.coe_add, ← List.ofFn_fin_append]
  exact congrArg _ (List.ofFn_congr hd (Fin.append i j)).symm

variable (N : G.GradedKlrPairModule.{v} k ν ν')

attribute [local instance] indModuleK

theorem mk_mul_toHom_one_tmul (a : G.KlrHull k μ.degree) (n : N.carrier) :
    Submodule.Quotient.mk (p := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier)
      ((a * ι.toHom 1) ⊗ₜ[ℤ] n) = Submodule.Quotient.mk (a ⊗ₜ[ℤ] n) := by
  refine (Submodule.Quotient.eq _).2 ?_
  have hm := ι.rel_mem N a (G.klrUnit k ν ⊗ₜ G.klrUnit k ν') n
  rwa [N.unit_smul, ← ι.map_unit_left, ← ι.map_unit_right,
    ← Algebra.TensorProduct.one_def] at hm

theorem gen_smul_mem (g : Gen I μ.degree) (d : ℤ) (x : ι.ind.obj ((forgetPair G k ν ν').obj N))
    (hx : x ∈ ι.indGrading N d) :
    (Hull.gen _ _ ∅ g : G.KlrHull k μ.degree) • x ∈ ι.indGrading N (d + G.klrDegree g) := by
  obtain ⟨z, hz, rfl⟩ := ι.exists_of_mem_indGrading N hx
  have hm := ι.mk_mem_indGrading N (smul_mem_indTensorPart (gen_mem_klrGradedPart g) hz)
  rw [add_comm]
  rw [Submodule.Quotient.mk_smul] at hm
  exact hm

theorem klrUnit_smul_mk (z : G.KlrHull k μ.degree ⊗[ℤ] N.carrier) :
    G.klrUnit k μ • Submodule.Quotient.mk
      (p := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier) z =
      Submodule.Quotient.mk z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [Submodule.Quotient.mk_zero, smul_zero]
  | tmul a n =>
    rw [← Submodule.Quotient.mk_smul, smul_tmul', smul_eq_mul,
      ← ι.mk_mul_toHom_one_tmul N (G.klrUnit k μ * a), (klrUnit_commute G k μ a).eq, mul_assoc,
      klrUnit_mul_toHom_one, ι.mk_mul_toHom_one_tmul]
  | add z z' hz hz' => rw [Submodule.Quotient.mk_add, smul_add, hz, hz']

theorem klrUnit_smul (x : ι.ind.obj ((forgetPair G k ν ν').obj N)) : G.klrUnit k μ • x = x := by
  obtain ⟨z, rfl⟩ :=
    Submodule.Quotient.mk_surjective (NonUnitalRingHom.inducedRelations ι.ringHom N.carrier) x
  exact ι.klrUnit_smul_mk N z

def gradedInd : G.GradedKlrModule k μ where
  carrier := ι.ind.obj ((forgetPair G k ν ν').obj N)
  instAddCommGroup := (ι.ind.obj ((forgetPair G k ν ν').obj N)).isAddCommGroup
  instModule := (ι.ind.obj ((forgetPair G k ν ν').obj N)).isModule
  instModuleK := indModuleK ι N
  instTower := ⟨fun c b x => by
    change (c • b) • x = (algebraMap k (G.KlrHull k μ.degree) c) • (b • x)
    exact (congrArg (· • x) (Algebra.smul_def c b)).trans (mul_smul _ _ _)⟩
  grading := ι.indGrading N
  isInternal := indGradingInternal G k ν ν' μ h ι N
  gen_smul_mem := ι.gen_smul_mem N
  klrUnit_smul := ι.klrUnit_smul N

theorem gradedInd_grading (d : ℤ) : (ι.gradedInd N).grading d = ι.indGrading N d :=
  rfl

variable {N} in
theorem ind_map_mem {N' : G.GradedKlrPairModule.{v} k ν ν'} (f : N ⟶ N') (d : ℤ)
    (x : ι.ind.obj ((forgetPair G k ν ν').obj N)) (hx : x ∈ ι.indGrading N d) :
    (ι.ind.map ((forgetPair G k ν ν').map f)).hom x ∈ ι.indGrading N' d := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨e, f', a, n, hef, ha, hn, rfl⟩ := hy
    exact Submodule.subset_span ⟨e, f', a, f.hom n, hef, ha, f.map_mem f' n hn, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y y' _ _ hy hy' => rw [map_add]; exact add_mem hy hy'
  | smul c y _ hy =>
    change (ι.ind.map ((forgetPair G k ν ν').map f)).hom
      (algebraMap k (G.KlrHull k μ.degree) c • y) ∈ _
    rw [LinearMap.map_smul]
    exact (ι.indGrading N' d).smul_mem c hy

end KlrParabolicInclusion

end SimpleGraph
