/-
Proof of the quantum Schur–Weyl decomposition.
-/
import Canon.QuantumGroup.SchurWeyl.Proofs.DoubleCentralizer
import Canon.QuantumGroup.SchurWeyl.Statements
import Canon.Lemmas.Algebra.FamilySplit
import Canon.Lemmas.QuantumSchurWeyl.HighestWeight
import Canon.Lemmas.QuantumSchurWeyl.Labelling
import Canon.Lemmas.QuantumSchurWeyl.RowWord
import Canon.Lemmas.QuantumSchurWeyl.WeightSpaces

/-!
# Jimbo's quantum Schur–Weyl decomposition

The tensor power splits along the Specht modules of the diagrams with at most `N` rows.  By the
double centraliser theorem the quantum group acts on each multiplicity space through all its
endomorphisms, and a comparison of levels identifies the highest weight of each with the diagram.
-/

open scoped TensorProduct DirectSum
open HeckeAlgebraB HeckeAlgebraB.TensorRep QuantumSchurWeyl

namespace QuantumGroup

/-- The representation on an invariant subspace. -/
private noncomputable def restrictRep {k A M : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] (π : A →ₐ[k] Module.End k M) (W : Submodule k M)
    (hW : ∀ a, ∀ w ∈ W, π a w ∈ W) : A →ₐ[k] Module.End k W :=
  AlgHom.ofLinearMap
    { toFun := fun a => (π a).restrict (hW a)
      map_add' := fun a b => LinearMap.ext fun w => Subtype.ext (by simp)
      map_smul' := fun c a => LinearMap.ext fun w => Subtype.ext (by simp) }
    (LinearMap.ext fun w => Subtype.ext (by simp))
    (fun a b => LinearMap.ext fun w => Subtype.ext (by simp))

/-- An invariant subspace of a finite-dimensional representation, as a representation. -/
private noncomputable def subRep {k A M : Type} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module.Finite k M] (π : A →ₐ[k] Module.End k M)
    (W : Submodule k M) (hW : ∀ a, ∀ w ∈ W, π a w ∈ W) : Hopf.FDRep k A where
  V := W
  ρ := restrictRep π W hW

/-- A representation onto all endomorphisms of a nonzero space is irreducible. -/
private theorem isIrreducibleRep_of_surjective {k A V : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Nontrivial V] {π : A →ₐ[k] Module.End k V}
    (h : Function.Surjective π) : Hopf.IsIrreducibleRep π := by
  refine ⟨inferInstance, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  refine Or.inr (Submodule.eq_top_iff'.2 fun v => ?_)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hw0
  obtain ⟨a, ha⟩ := h (φ.smulRight v)
  have := hW a w hw
  rwa [ha, LinearMap.smulRight_apply, hφ, one_smul] at this

/-- An element acting as one on `M` and as zero on a nonzero `M'` separates their classes. -/
private theorem isEmpty_iso_of_separated {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {M M' : Hopf.FDRep k A} [Nontrivial M'.V] {a : A} (h1 : M.ρ a = 1) (h0 : M'.ρ a = 0) :
    IsEmpty (M ≅ M') := ⟨fun i => by
  obtain ⟨w, hw⟩ := exists_ne (0 : M'.V)
  let e := i.symm
  have he := LinearMap.congr_fun (e.hom.2 a) w
  rw [h1, h0, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
    Module.End.one_apply] at he
  have hid : e.inv.1 ∘ₗ e.hom.1 = LinearMap.id :=
    (Hopf.FDRep.comp_val _ _).symm.trans (congrArg Subtype.val e.hom_inv_id)
  exact hw ((LinearMap.congr_fun hid w).symm.trans (by rw [LinearMap.comp_apply, ← he, map_zero]))⟩

/-- Two surjective representations give a surjective one on the tensor product. -/
private theorem surjective_map_tensor {k A B V W : Type*} [Field k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup W]
    [Module k W] [Module.Finite k W] {π : A →ₐ[k] Module.End k V} {σ : B →ₐ[k] Module.End k W}
    (hπ : Function.Surjective π) (hσ : Function.Surjective σ) :
    Function.Surjective ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V)
      (N := W)).comp (Algebra.TensorProduct.map π σ)) := by
  intro f
  obtain ⟨z, rfl⟩ := (homTensorHomEquiv k V W V W).surjective f
  obtain ⟨y, rfl⟩ := TensorProduct.map_surjective
    (g := π.toLinearMap) hπ (g' := σ.toLinearMap) hσ z
  refine ⟨y, ?_⟩
  rw [homTensorHomEquiv_apply]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The Specht representation is onto all endomorphisms. -/
private theorem surjective_spechtRep {k : Type*} [Field k] {n : ℕ} {v : kˣ}
    (hv : Seminormal.IsGeneric ((v : k) * v)) (μ : YoungDiagram) (hμ : μ.card = n) :
    Function.Surjective (spechtRep v hv μ hμ).ρ := by
  classical
  intro g
  obtain ⟨x, hx⟩ := Seminormal.Specht.action_surjective hv n
    (Pi.single (⟨μ, hμ⟩ : Seminormal.YD n) g)
  refine ⟨(sqEquiv v).symm x, ?_⟩
  have e : (spechtRep v hv μ hμ).ρ ((sqEquiv v).symm x) =
      SimpleFamily.action k (HeckeAlgebraB k ((v : k) * v - 1) ((v : k) * v) n)
        (fun η => Seminormal.Specht hv η) (sqEquiv v ((sqEquiv v).symm x))
        (⟨μ, hμ⟩ : Seminormal.YD n) := rfl
  rw [e, AlgEquiv.apply_symm_apply, hx]
  exact Pi.single_eq_same _ _

variable {N n : ℕ}

/-- The diagrams with `n` cells and at most `N` rows are finitely many. -/
private theorem finite_shapes :
    Finite {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} :=
  Finite.of_injective (fun μ => (⟨μ.1, μ.2.1⟩ : Seminormal.YD n))
    fun _ _ h => Subtype.ext (congrArg (fun η : Seminormal.YD n => η.1) h)

/-- A word of antitone weight gives a diagram of that weight. -/
private theorem exists_diagram (f : Fin n → Fin N) (hf : Antitone fun a => letterCount f a) :
    ∃ μ : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N},
      ∀ a : Fin N, μ.1.rowLen a = letterCount f a := by
  classical
  obtain ⟨μ, hμ, hrow⟩ := YoungDiagram.exists_rowSeq_eq _ hf
  refine ⟨⟨μ, ?_, hμ⟩, fun a => congrFun hrow a⟩
  rw [← YoungDiagram.sum_rowLen hμ, Finset.sum_range]
  calc ∑ a : Fin N, μ.rowLen a = ∑ a : Fin N, letterCount f a :=
        Finset.sum_congr rfl fun a _ => congrFun hrow a
    _ = n := by
        simp only [letterCount]
        rw [← Finset.card_eq_sum_card_fiberwise fun m _ => Finset.mem_univ (f m), Finset.card_univ,
          Fintype.card_fin]

/-- The conditions on a representation labelled by the highest weight `l`. -/
private def IsHighestWeightRep (q : ℂˣ) (l : Fin N → ℕ)
    (L : Hopf.FDRep ℂ (Uq ℂ q (glLattice N))) : Prop :=
  Hopf.IsIrreducibleRep L.ρ ∧ ∃ v : L.V, v ≠ 0 ∧
    (∀ i, L.ρ (Uq.E ℂ q (glLattice N) i) v = 0) ∧
    ∀ j : Fin N, L.ρ (Uq.K ℂ q (glLattice N) (Pi.single j 1)) v = (q : ℂ) ^ l j • v

/-- The decomposition, given the two facts on highest weights. -/
private theorem decomposition_aux (q : ℂˣ) (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (hN : 1 ≤ N) (hn : 1 ≤ n)
    (hA : ∀ (l : Fin N → ℕ) (L L' : Hopf.FDRep ℂ (Uq ℂ q (glLattice N))),
      IsHighestWeightRep q l L → IsHighestWeightRep q l L' → Nonempty (L' ≅ L))
    (hB : ∀ (l : Fin N → ℕ) (L : Hopf.FDRep ℂ (Uq ℂ q (glLattice N))),
      IsHighestWeightRep q l L → Antitone l) :
    ∃ ρ : HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n →ₐ[ℂ]
        Module.End ℂ (⨂[ℂ]^n (Fin N → ℂ)),
      (∀ i, ρ (HeckeAlgebraB.T _ _ i) =
        TensorPower.adjacentOperator ℂ (Fin N → ℂ) n i (jimboRMatrix q N)) ∧
      ∃ hcomm : ∀ (x : Uq ℂ q (glLattice N)) h,
        Commute (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n x) (ρ h),
      ∃ (L : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} →
            Hopf.FDRep ℂ (Uq ℂ q (glLattice N)))
        (S : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} →
            Hopf.FDRep ℂ (HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n)),
        (∀ μ, (Hopf.IsIrreducibleRep (L μ).ρ ∧ ∃ v : (L μ).V, v ≠ 0 ∧
              (∀ i, (L μ).ρ (Uq.E ℂ q (glLattice N) i) v = 0) ∧
              ∀ j : Fin N, (L μ).ρ (Uq.K ℂ q (glLattice N) (Pi.single j 1)) v =
                (q : ℂ) ^ μ.1.rowLen j • v) ∧
          ∀ L' : Hopf.FDRep ℂ (Uq ℂ q (glLattice N)),
            (Hopf.IsIrreducibleRep L'.ρ ∧ ∃ v : L'.V, v ≠ 0 ∧
              (∀ i, L'.ρ (Uq.E ℂ q (glLattice N) i) v = 0) ∧
              ∀ j : Fin N, L'.ρ (Uq.K ℂ q (glLattice N) (Pi.single j 1)) v =
                (q : ℂ) ^ μ.1.rowLen j • v) →
            Nonempty (L' ≅ L μ)) ∧
        (∀ μ, HeckeAlgebraB.IsSpechtSpecialization q μ.1 μ.2.1 (S μ) ∧
          ∀ S', HeckeAlgebraB.IsSpechtSpecialization q μ.1 μ.2.1 S' → Nonempty (S' ≅ S μ)) ∧
        (∀ μ, μ.1.colLen 0 = 1 → Module.finrank ℂ (S μ).V = 1 ∧
          ∀ i, (S μ).ρ (HeckeAlgebraB.T _ _ i) = (q : ℂ) • 1) ∧
        (∀ μ ν, μ ≠ ν → IsEmpty (L μ ≅ L ν) ∧ IsEmpty (S μ ≅ S ν)) ∧
        ∃ P : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} →
            Hopf.FDRep ℂ
              (Uq ℂ q (glLattice N) ⊗[ℂ] HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n),
          (∀ μ, Hopf.IsOuterTensorProduct (L μ).ρ (S μ).ρ (P μ).ρ) ∧
          Hopf.IsDirectSumRep
            (Algebra.TensorProduct.lift (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n)
              ρ hcomm) (fun μ => (P μ).ρ) ∧
          (∀ μ, Hopf.IsIrreducibleRep (P μ).ρ) ∧
          ∀ μ ν, μ ≠ ν → IsEmpty (P μ ≅ P ν) := by
  classical
  obtain ⟨-, -, -, -, ρ, hT, -, -, hcent⟩ := hecke_gl_double_centralizer_proved q hq hN hn
  simp only [braidHom_σ_eq] at hT
  set π := Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n with hπ
  have hcomm : ∀ x h, Commute (π x) (ρ h) := fun x h => by
    have hx : π x ∈ π.range := ⟨x, rfl⟩
    rw [hcent, Subalgebra.mem_centralizer_iff] at hx
    exact (hx (ρ h) ⟨h, rfl⟩).symm
  refine ⟨ρ, hT, hcomm, ?_⟩
  have hroot : ∀ m : ℕ, 0 < m → (q : ℂ) ^ m ≠ 1 :=
    fun m hm h => hq m hm (Units.ext (by simpa using h))
  have hgen := isGeneric_mul_self q.ne_zero hroot
  -- the action of the Hecke algebra in the other normalisation
  let φ : HeckeAlgebraB ℂ ((q : ℂ) * q - 1) ((q : ℂ) * q) n →ₐ[ℂ]
      Module.End ℂ (⨂[ℂ]^n (Fin N → ℂ)) := ρ.comp (sqEquiv q).symm.toAlgHom
  have hρφ : ∀ h, ρ h = φ (sqEquiv q h) := fun h =>
    congrArg ρ ((sqEquiv q).symm_apply_apply h).symm
  have hcommφ : ∀ x r, Commute (π x) (φ r) := fun x r => hcomm x _
  have hwords : ∀ r, toWords ℂ N n (φ r) = tensorHecke (q : ℂ) r := by
    have h : ((toWords ℂ N n).toAlgHom.comp ρ) =
        (tensorHecke (q : ℂ)).comp (sqEquiv q).toAlgHom := by
      refine algHom_ext _ _ fun i => ?_
      change toWords ℂ N n (ρ (T _ _ i)) = tensorHecke (q : ℂ) (sqEquiv q (T _ _ i))
      rw [hT, conj_adjacentOperator, sqEquiv_T, map_smul, tensorHecke, rep_T, exchange,
        Units.val_inv_eq_inv_val]
    intro r
    have := DFunLike.congr_fun h ((sqEquiv q).symm r)
    simpa [φ] using this
  -- the Specht modules of the diagrams with at most `N` rows
  have := finite_shapes (N := N) (n := n)
  let := Fintype.ofFinite {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N}
  let b := fun μ : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} =>
    Seminormal.Specht.basis hgen (⟨μ.1, μ.2.1⟩ : Seminormal.YD n)
  have hsurj : Function.Surjective (SimpleFamily.action ℂ
      (HeckeAlgebraB ℂ ((q : ℂ) * q - 1) ((q : ℂ) * q) n)
      fun μ : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} =>
        Seminormal.Specht hgen (⟨μ.1, μ.2.1⟩ : Seminormal.YD n)) := by
    intro g
    obtain ⟨x, hx⟩ := Seminormal.Specht.action_surjective hgen n fun η =>
      if hη : η.1.colLen 0 ≤ N then g ⟨η.1, η.2, hη⟩ else 0
    refine ⟨x, funext fun μ => ?_⟩
    have := congrFun hx (⟨μ.1, μ.2.1⟩ : Seminormal.YD n)
    rw [dif_pos μ.2.2] at this
    exact this
  have hker : ∀ r, SimpleFamily.action ℂ (HeckeAlgebraB ℂ ((q : ℂ) * q - 1) ((q : ℂ) * q) n)
      (fun μ : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} =>
        Seminormal.Specht hgen (⟨μ.1, μ.2.1⟩ : Seminormal.YD n)) r = 0 → φ r = 0 := by
    intro r hr
    apply (toWords ℂ N n).injective
    rw [hwords, map_zero]
    exact tensorHecke_eq_zero q hgen fun η hη =>
      LinearMap.ext fun w => LinearMap.congr_fun (congrFun hr ⟨η.1, η.2, hη⟩) w
  choose t₀ x₀ r₀ hx₀ hx₀' hr₀ hne₀ using
    fun μ : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} =>
      exists_weight_vector (N := N) q hgen μ.1 μ.2.1 μ.2.2
  let W := SimpleFamily.multSpace b hsurj φ t₀
  have hW : ∀ μ (x : Uq ℂ q (glLattice N)), ∀ w ∈ W μ, π x w ∈ W μ := fun μ x w hw =>
    SimpleFamily.apply_mem_multSpace b hsurj φ t₀ (hcommφ x) μ hw
  have := Module.Finite.equiv (wordEquiv ℂ N n).symm
  let L : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} →
      Hopf.FDRep ℂ (Uq ℂ q (glLattice N)) := fun μ => subRep π (W μ) (hW μ)
  let S : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} →
      Hopf.FDRep ℂ (HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n) := fun μ =>
    spechtRep q hgen μ.1 μ.2.1
  -- the quantum group is onto every family of endomorphisms of the multiplicity spaces
  have hjoint : ∀ ψ : ∀ μ, Module.End ℂ (W μ),
      ∃ a : Uq ℂ q (glLattice N), ∀ μ, (L μ).ρ a = ψ μ := by
    intro ψ
    obtain ⟨x, hx, hxψ⟩ := SimpleFamily.exists_commute_extend b hsurj φ hker t₀ ψ
    have hmem : x ∈ π.range := by
      rw [hcent, Subalgebra.mem_centralizer_iff]
      rintro _ ⟨h, rfl⟩
      change ρ h * x = x * ρ h
      rw [hρφ]
      exact (hx _).eq.symm
    obtain ⟨a, rfl⟩ := hmem
    exact ⟨a, fun μ => LinearMap.ext fun w => Subtype.ext (hxψ μ w)⟩
  have hsurjL : ∀ μ, Function.Surjective (L μ).ρ := fun μ g => by
    obtain ⟨a, ha⟩ := hjoint (Pi.single μ g)
    exact ⟨a, (ha μ).trans (Pi.single_eq_same _ _)⟩
  -- a vector of the weight of the diagram
  have hweight : ∀ μ, ∃ l, IsWeightVector q hq (W μ) (r₀ μ) l := by
    intro μ
    refine ⟨φ (x₀ μ) ((wordEquiv ℂ N n).symm (bas (r₀ μ))), ?_, ?_, fun a => ?_⟩
    · have e : φ (SimpleFamily.unit b hsurj μ (t₀ μ) (t₀ μ)) = φ (x₀ μ) := by
        refine SimpleFamily.map_congr_of_action_eq φ hker ?_
        rw [SimpleFamily.action_unit]
        funext ν
        refine LinearMap.ext fun w => ?_
        rcases eq_or_ne ν μ with rfl | hν
        · rw [Pi.single_eq_same]
          exact (hx₀ ν w).symm
        · rw [Pi.single_eq_of_ne hν, LinearMap.zero_apply]
          exact (LinearMap.congr_fun (hx₀' μ ⟨ν.1, ν.2.1⟩ fun h => hν (Subtype.ext h)) w).symm
      exact ⟨_, LinearMap.congr_fun e _⟩
    · intro h0
      refine hne₀ μ ?_
      rw [← hwords, toWords_bas, ← wordEquiv_symm_bas, h0, map_zero]
    · rw [← Module.End.mul_apply, (hcommφ _ _).eq, Module.End.mul_apply,
        tensorPowerRep_K_word q hq, map_smul]
  have hnt : ∀ μ, Nontrivial (L μ).V := fun μ => by
    obtain ⟨l, hl, hl0, -⟩ := hweight μ
    exact ⟨⟨⟨l, hl⟩, 0, fun h => hl0 (congrArg Subtype.val h)⟩⟩
  have hirr : ∀ μ, Hopf.IsIrreducibleRep (L μ).ρ := fun μ =>
    haveI := hnt μ
    isIrreducibleRep_of_surjective (hsurjL μ)
  have hhw : ∀ μ f l, IsWeightVector q hq (W μ) f l →
      (∀ i, π (Uq.E ℂ q (glLattice N) i) l = 0) →
      IsHighestWeightRep q (fun a => letterCount f a) (L μ) := fun μ f l hl hE =>
    ⟨hirr μ, ⟨l, hl.1⟩, fun h => hl.2.1 (congrArg Subtype.val h), fun i => Subtype.ext (hE i),
      fun j => Subtype.ext (hl.2.2 j)⟩
  have hsep : ∀ μ ν, μ ≠ ν → ∃ a, (L μ).ρ a = 1 ∧ (L ν).ρ a = 0 := fun μ ν hne => by
    obtain ⟨a, ha⟩ := hjoint (Pi.single μ 1)
    exact ⟨a, (ha μ).trans (Pi.single_eq_same μ 1), (ha ν).trans (Pi.single_eq_of_ne hne.symm 1)⟩
  -- the highest weight is the diagram
  choose f hf hfhw hfmax using fun μ => exists_highest_weight q hq (hW μ) (hweight μ)
  choose lf hlf hlfE using hfhw
  choose σ hσ using fun μ => exists_diagram (f μ) (hB _ _ (hhw μ _ _ (hlf μ) (hlfE μ)))
  have hσinj : Function.Injective σ := fun μ ν h => by
    by_contra hne
    obtain ⟨a, h1, h0⟩ := hsep μ ν hne
    have hfun : (fun a => letterCount (f ν) a) = fun a => letterCount (f μ) a :=
      funext fun a => by rw [← hσ, ← hσ, h]
    obtain ⟨e⟩ := hA _ _ _ (hhw μ _ _ (hlf μ) (hlfE μ)) (hfun ▸ hhw ν _ _ (hlf ν) (hlfE ν))
    have := hnt ν
    exact (isEmpty_iso_of_separated h1 h0).false e.symm
  have hlevel : ∀ μ, level (f μ) ≤ level (r₀ μ) := by
    have hlev : ∀ μ, level (f μ) = level (r₀ (σ μ)) := fun μ => by
      apply Int.ofNat.inj
      change (level (f μ) : ℤ) = level (r₀ (σ μ))
      rw [level_eq_sum_letterCount, level_eq_sum_letterCount]
      exact Finset.sum_congr rfl fun a _ => by rw [hr₀, hσ]
    have hbij := Finite.injective_iff_bijective.1 hσinj
    have hsum : ∑ μ, level (r₀ μ) = ∑ μ, level (f μ) := by
      rw [← (Equiv.ofBijective σ hbij).sum_comp fun μ => level (r₀ μ)]
      exact Finset.sum_congr rfl fun μ _ => (hlev μ).symm
    exact fun μ => ((Finset.sum_eq_sum_iff_of_le fun ν _ => hf ν).1 hsum μ (Finset.mem_univ μ)).ge
  have hhwμ : ∀ μ, IsHighestWeightRep q (fun a => μ.1.rowLen a) (L μ) := fun μ => by
    obtain ⟨l, hl, hlE⟩ := hfmax μ (hlevel μ)
    have := hhw μ _ l hl hlE
    simpa only [hr₀] using this
  refine ⟨L, S, fun μ => ⟨hhwμ μ, fun L' hL' => hA _ _ _ (hhwμ μ) hL'⟩, fun μ =>
    ⟨isSpechtSpecialization_spechtRep q hgen _ _, fun S' hS' => nonempty_iso_spechtRep q hgen hS'⟩,
    fun μ hμ => ⟨finrank_spechtRep_of_colLen_eq_one hgen _ _ hμ,
      spechtRep_T_of_colLen_eq_one hgen _ _ hμ⟩,
    fun μ ν hne => ⟨?_, ?_⟩, fun μ => @Hopf.FDRep.mk ℂ
      (Uq ℂ q (glLattice N) ⊗[ℂ] HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n) _ _ _
      ((L μ).V ⊗[ℂ] (S μ).V) _ _ _ (Hopf.extTensorRep (L μ).ρ (S μ).ρ),
    fun μ => ⟨.refl ℂ _, fun _ _ => rfl⟩,
    ⟨SimpleFamily.splitEquiv b hsurj φ hker t₀, fun t v μ => ?_⟩, fun μ => ?_,
    fun μ ν hne => ?_⟩
  · obtain ⟨a, h1, h0⟩ := hsep μ ν hne
    have := hnt ν
    exact isEmpty_iso_of_separated h1 h0
  · obtain ⟨x, hx⟩ := Seminormal.Specht.action_surjective hgen n
      (Pi.single (⟨μ.1, μ.2.1⟩ : Seminormal.YD n) 1)
    have hne' : (⟨ν.1, ν.2.1⟩ : Seminormal.YD n) ≠ ⟨μ.1, μ.2.1⟩ := fun h =>
      hne (Subtype.ext (congrArg Subtype.val h).symm)
    have hact : ∀ (η : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N}),
        (S η).ρ ((sqEquiv q).symm x) =
          Pi.single (M := fun ξ => Module.End ℂ (Seminormal.Specht hgen ξ))
            (⟨μ.1, μ.2.1⟩ : Seminormal.YD n) 1 (⟨η.1, η.2.1⟩ : Seminormal.YD n) := fun η => by
      have e : (S η).ρ ((sqEquiv q).symm x) =
          SimpleFamily.action ℂ (HeckeAlgebraB ℂ ((q : ℂ) * q - 1) ((q : ℂ) * q) n)
            (fun ξ => Seminormal.Specht hgen ξ) (sqEquiv q ((sqEquiv q).symm x))
            (⟨η.1, η.2.1⟩ : Seminormal.YD n) := rfl
      rw [e, AlgEquiv.apply_symm_apply, hx]
    have := (isIrreducibleRep_spechtRep hgen ν.1 ν.2.1).1
    exact isEmpty_iso_of_separated ((hact μ).trans (Pi.single_eq_same _ _))
      ((hact ν).trans (Pi.single_eq_of_ne hne' _))
  · induction t using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero, LinearMap.zero_apply]
      erw [map_zero]
      rfl
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply]
      erw [map_add, DirectSum.add_apply, hx, hy]
    | tmul x h =>
      rw [Algebra.TensorProduct.lift_tmul, Module.End.mul_apply]
      show SimpleFamily.splitEquiv b hsurj φ hker t₀ (π x (ρ h v)) μ =
        TensorProduct.map ((L μ).ρ x) ((S μ).ρ h) (SimpleFamily.splitEquiv b hsurj φ hker t₀ v μ)
      rw [hρφ]
      exact SimpleFamily.splitEquiv_apply_commute b hsurj φ hker t₀ (hcommφ x) _ v μ
  · have := hnt μ
    have := (isIrreducibleRep_spechtRep hgen μ.1 μ.2.1).1
    have : Nontrivial ((L μ).V ⊗[ℂ] (S μ).V) := by
      refine Module.nontrivial_of_finrank_pos (R := ℂ) ?_
      rw [Module.finrank_tensorProduct]
      exact Nat.mul_pos Module.finrank_pos Module.finrank_pos
    exact isIrreducibleRep_of_surjective
      (surjective_map_tensor (hsurjL μ) (surjective_spechtRep hgen μ.1 μ.2.1))
  · obtain ⟨a, h1, h0⟩ := hsep μ ν hne
    have := hnt ν
    have := (isIrreducibleRep_spechtRep hgen ν.1 ν.2.1).1
    have : Nontrivial ((L ν).V ⊗[ℂ] (S ν).V) := by
      refine Module.nontrivial_of_finrank_pos (R := ℂ) ?_
      rw [Module.finrank_tensorProduct]
      exact Nat.mul_pos Module.finrank_pos Module.finrank_pos
    refine isEmpty_iso_of_separated (a := a ⊗ₜ 1) ?_ ?_
    · show TensorProduct.map ((L μ).ρ a) ((S μ).ρ 1) = 1
      rw [h1, map_one, TensorProduct.map_one]
    · show TensorProduct.map ((L ν).ρ a) ((S ν).ρ 1) = 0
      rw [h0, TensorProduct.map_zero_left]

/-- A module of natural highest weight, written out. -/
private theorem isGlHighestWeightModule_iff (q : ℂˣ) (l : Fin N → ℕ)
    (L : Hopf.FDRep ℂ (Uq ℂ q (glLattice N))) :
    IsGlHighestWeightModule q (fun j => (l j : ℤ)) L ↔
      Hopf.IsIrreducibleRep L.ρ ∧ ∃ v : L.V, v ≠ 0 ∧
        (∀ i, L.ρ (Uq.E ℂ q (glLattice N) i) v = 0) ∧
        ∀ j : Fin N, L.ρ (Uq.K ℂ q (glLattice N) (Pi.single j 1)) v = (q : ℂ) ^ l j • v := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩ <;>
    simpa only [zpow_natCast] using h.2

/-- Jimbo's quantum Schur–Weyl decomposition.

Route: the source quotes the theorem without proof. Its first claim is half of
`QuantumGroup.hecke_gl_double_centralizer_proved`: the images of the quantum group and of the Hecke
algebra are the centralisers of each other. The theory of the Hecke algebra at generic parameter,
which the source takes from Geck and Pfeiffer, is
`HeckeAlgebraB.Seminormal.Specht.action_surjective` (semisimplicity and simple modules),
`HeckeAlgebraB.isSpechtSpecialization_spechtRep` and `HeckeAlgebraB.nonempty_iso_spechtRep` (their
labels). A simple module over the quantum group is determined by its highest weight
(`QuantumSchurWeyl.nonempty_iso_of_highestWeight`), which is a partition
(`QuantumSchurWeyl.antitone_highestWeight`). Departure: complete reducibility over the quantum group
is not used, since it acts on each multiplicity space by all endomorphisms; the highest weight of
this space is identified with its diagram by comparing the levels of weights. -/
theorem schurWeyl_decomposition_proved (q : ℂˣ) (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) :
    ∃ ρ : HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n →ₐ[ℂ]
        Module.End ℂ (⨂[ℂ]^n (Fin N → ℂ)),
      (∀ i, ρ (@HeckeAlgebraB.braidHom _ _ _ 1 invertibleOne n (Braid.BraidGroup.σ i)) =
        TensorPower.adjacentOperator ℂ (Fin N → ℂ) n i (jimboRMatrix q N)) ∧
      ∃ hcomm : ∀ (x : Uq ℂ q (glLattice N)) h,
        Commute (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n x) (ρ h),
      ∃ (L : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} →
            Hopf.FDRep ℂ (Uq ℂ q (glLattice N)))
        (S : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} →
            Hopf.FDRep ℂ (HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n)),
        (∀ μ, IsGlHighestWeightModule q (fun j => (μ.1.rowLen j : ℤ)) (L μ) ∧
          ∀ L' : Hopf.FDRep ℂ (Uq ℂ q (glLattice N)),
            IsGlHighestWeightModule q (fun j => (μ.1.rowLen j : ℤ)) L' →
            Nonempty (L' ≅ L μ)) ∧
        (∀ μ, HeckeAlgebraB.IsSpechtSpecialization q μ.1 μ.2.1 (S μ) ∧
          ∀ S', HeckeAlgebraB.IsSpechtSpecialization q μ.1 μ.2.1 S' → Nonempty (S' ≅ S μ)) ∧
        (∀ μ, μ.1.colLen 0 = 1 → Module.finrank ℂ (S μ).V = 1 ∧
          ∀ i, (S μ).ρ (@HeckeAlgebraB.braidHom _ _ _ 1 invertibleOne n (Braid.BraidGroup.σ i)) =
            (q : ℂ) • 1) ∧
        (∀ μ ν, μ ≠ ν → IsEmpty (L μ ≅ L ν) ∧ IsEmpty (S μ ≅ S ν)) ∧
        ∃ P : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} →
            Hopf.FDRep ℂ
              (Uq ℂ q (glLattice N) ⊗[ℂ] HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n),
          (∀ μ, Hopf.IsOuterTensorProduct (L μ).ρ (S μ).ρ (P μ).ρ) ∧
          Hopf.IsDirectSumRep
            (Algebra.TensorProduct.lift (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n)
              ρ hcomm) (fun μ => (P μ).ρ) ∧
          (∀ μ, Hopf.IsIrreducibleRep (P μ).ρ) ∧
          ∀ μ ν, μ ≠ ν → IsEmpty (P μ ≅ P ν) := by
  simp only [braidHom_σ_eq, isGlHighestWeightModule_iff]
  exact decomposition_aux q hq hN hn
    (fun _ _ _ h h' => nonempty_iso_of_highestWeight hq h h')
    fun _ L h => let ⟨_, hv, hE, hK⟩ := h.2; antitone_highestWeight hq L hv hE hK

end QuantumGroup
