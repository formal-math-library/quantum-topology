/-
Tests of the weight system of a Lie algebra.
-/
import Canon.ChordDiagram.LieWeightSystem.Sanity
import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Canon.Lemmas.Links3.Jacobi.LieWeightBasis
import Canon.Published3.Jacobi.LieWeight
import Mathlib.Algebra.Lie.Matrix

/-!
# Tests of the weight system of a Lie algebra

The weight system of a Lie algebra with an invariant form does not depend on the orthonormal basis.
On strands it is a homomorphism of algebras which sends a chord to the Casimir element.  On one
circle it extends the weight system of chord diagrams; the value at the empty diagram is the
dimension of the representation, and for the matrices of size two a tripod has the value `24`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published3.LieWeight

open Jacobi

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm K L} (hB : B.lieInvariant L)
  (b : Module.Basis ι K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)

section general

/-- On an interval one reads off an entry of the matrix. -/
theorem skeletonValue_interval {S : Type} {κ : S → SiteKind} {n : S → Type*} [∀ s, Fintype (n s)]
    (i j : ∀ s : {s // κ s = .interval}, n s) {s : S} (h : κ s = .interval)
    (M : Matrix (n s) (n s) K) : skeletonValue K i j s M = M (i ⟨s, h⟩) (j ⟨s, h⟩) := by
  rw [skeletonValue, dif_pos h]
  rfl

/-- On a circle one takes the trace. -/
theorem skeletonValue_circle {S : Type} {κ : S → SiteKind} {n : S → Type*} [∀ s, Fintype (n s)]
    (i j : ∀ s : {s // κ s = .interval}, n s) {s : S} (h : κ s = .circle)
    (M : Matrix (n s) (n s) K) : skeletonValue K i j s M = M.trace := by
  rw [skeletonValue, dif_neg (by rw [h]; decide)]
  rfl

variable {S : Type} [Fintype S] {κ : S → SiteKind} (hκ : ∀ s, κ s = .interval ∨ κ s = .circle)
  {n : S → Type*} [∀ s, Fintype (n s)] [∀ s, DecidableEq (n s)]
  (ρ : ∀ s, L →ₗ⁅K⁆ Matrix (n s) (n s) K)

/-- The value at a diagram, as a sum over the colourings of its edges. -/
theorem lieWeight_of {E : Type*} [Fintype E] [DecidableEq E] (D : TangleDiagram S)
    (q : HalfEdge D.V D.L → E) (hq : Function.Surjective q)
    (hq' : ∀ x y, q x = q y ↔ y = x ∨ y = D.graph.pair x)
    (i j : ∀ s : {s // κ s = .interval}, n s) :
    lieWeight B hB b hb hκ ρ (TangleSpace.of K κ D) i j = ∑ c : E → ι,
      (∏ v, -B ⁅b (c (q (.inl (v, 0)))), b (c (q (.inl (v, 1))))⁆ (b (c (q (.inl (v, 2)))))) *
        ∏ s, skeletonValue K i j s
          ((D.legs s).map fun l => ρ s (b (c (q (.inr l))))).prod := by
  rw [lieWeight, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.coe_ofLinearEquiv,
    Matrix.of_apply, LinearMap.pi_apply, LinearMap.pi_apply, TangleSpace.tensorLift_of,
    TangleDiagram.tensorSum_eq_sum_comp _ _ D q hq hq']
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [List.map_map]
  rfl

/-- The value at a chord between two components, or on one component. -/
theorem lieWeight_strandChord [DecidableEq S] (s t : S) (i j : ∀ s : {s // κ s = .interval}, n s) :
    lieWeight B hB b hb hκ ρ (TangleSpace.of K κ (SmallDiagram.strandChord s t)) i j =
      ∑ a, ∏ u, skeletonValue K i j u
        ((if u = s then ρ u (b a) else 1) * if u = t then ρ u (b a) else 1) := by
  have h : ∀ x y : HalfEdge Empty (Fin 2),
      () = () ↔ y = x ∨ y = SmallDiagram.chordGraph.pair x := by decide
  rw [lieWeight_of (E := Unit) hB b hb _ _ _ (fun _ => ()) (fun _ => ⟨Sum.inr (0 : Fin 2), rfl⟩) h]
  refine Fintype.sum_equiv (Equiv.funUnique Unit ι) _ _ fun c => ?_
  refine (one_mul _).trans (Finset.prod_congr rfl fun u _ => congrArg _ ?_)
  change (((if u = s then [(0 : Fin 2)] else []) ++ if u = t then [1] else []).map
    fun _ => ρ u (b (c ()))).prod = _
  split_ifs <;> simp

/-- The weight system does not depend on the orthonormal basis. -/
theorem lieWeight_basis {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (b' : Module.Basis ι' K L)
    (hb' : ∀ i j, B (b' i) (b' j) = if i = j then 1 else 0) :
    lieWeight B hB b' hb' hκ ρ = lieWeight B hB b hb hκ ρ := by
  refine TangleSpace.hom_ext fun D => ?_
  ext i j
  obtain ⟨E, _, _, q, hq, hq'⟩ := exists_edges D.graph
  rw [lieWeight_of hB b hb hκ ρ D q hq hq', lieWeight_of hB b' hb' hκ ρ D q hq hq']
  exact sum_multilinear_eq b b' hb hb' hq D.graph.pair_ne hq'
    (factorMultilinear B ρ (skeletonValue K i j) D)

end general

section strands

variable {S : Type} [Fintype S] [DecidableEq S] {n : S → Type*} [∀ s, Fintype (n s)]
  [∀ s, DecidableEq (n s)] (ρ : ∀ s, L →ₗ⁅K⁆ Matrix (n s) (n s) K)

omit [DecidableEq S] in
/-- The value at a diagram on strands, as a sum over the colourings of its legs. -/
theorem lieWeight_strands (D : TangleDiagram S)
    (i j : ∀ s : {s // (fun _ : S => SiteKind.interval) s = .interval}, n s) :
    lieWeight B hB b hb (fun _ => Or.inl rfl) ρ (TangleSpace.of K (fun _ => .interval) D) i j =
      ∑ c : D.L → ι, D.graph.stateSum (fun x y z => -B ⁅b x, b y⁆ (b z)) c *
        ∏ s, ((D.legs s).map fun l => ρ s (b (c l))).prod (i ⟨s, rfl⟩) (j ⟨s, rfl⟩) := by
  rw [lieWeight, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.coe_ofLinearEquiv,
    Matrix.of_apply, LinearMap.pi_apply, LinearMap.pi_apply, TangleSpace.tensorLift_of]
  refine Finset.sum_congr rfl fun c _ => congrArg _ (Finset.prod_congr rfl fun s _ => ?_)
  refine (skeletonValue_interval _ _ rfl _).trans ?_
  rw [List.map_map]
  rfl

/-- On strands, the weight system is a homomorphism of algebras. -/
theorem lieWeight_mul (x y : TangleSpace K fun _ : S => .interval) :
    lieWeight B hB b hb (fun _ => Or.inl rfl) ρ (x * y) =
      lieWeight B hB b hb (fun _ => Or.inl rfl) ρ x *
        lieWeight B hB b hb (fun _ => Or.inl rfl) ρ y := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hadd x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hadd y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
    | hsmul r y hy => rw [mul_smul_comm, map_smul, hy, map_smul, mul_smul_comm]
    | hof E =>
      ext i j
      change lieWeight B hB b hb _ ρ (TangleSpace.stack K _ (fun _ => Or.inl rfl)
        (TangleSpace.of K _ D) (TangleSpace.of K _ E)) i j = _
      rw [TangleSpace.stack_of_of, Matrix.mul_apply]
      simp_rw [lieWeight_strands]
      let e : (∀ s, n s) ≃ ∀ s : {s // (fun _ : S => SiteKind.interval) s = .interval}, n s :=
        { toFun := fun k s => k s
          invFun := fun k s => k ⟨s, rfl⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h (c : D.L → ι) (d : E.L → ι) :
          ∏ s, ((((D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr).map
            fun l : D.L ⊕ E.L => ρ s (b (Sum.elim c d l))).prod (i ⟨s, rfl⟩) (j ⟨s, rfl⟩)) =
          ∑ k : ∀ s : {s // (fun _ : S => SiteKind.interval) s = .interval}, n s,
            (∏ s, ((D.legs s).map fun l => ρ s (b (c l))).prod (i ⟨s, rfl⟩) (k ⟨s, rfl⟩)) *
            ∏ s, ((E.legs s).map fun l => ρ s (b (d l))).prod (k ⟨s, rfl⟩) (j ⟨s, rfl⟩) := by
        refine Eq.trans ?_ (Fintype.sum_equiv e (fun k =>
          ∏ s, ((D.legs s).map fun l => ρ s (b (c l))).prod (i ⟨s, rfl⟩) (k s) *
            ((E.legs s).map fun l => ρ s (b (d l))).prod (k s) (j ⟨s, rfl⟩)) _
            fun k => Finset.prod_mul_distrib)
        rw [← Fintype.piFinset_univ]
        refine Eq.trans ?_ (Finset.prod_univ_sum (fun _ => Finset.univ) fun s k =>
          ((D.legs s).map fun l => ρ s (b (c l))).prod (i ⟨s, rfl⟩) k *
            ((E.legs s).map fun l => ρ s (b (d l))).prod k (j ⟨s, rfl⟩))
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [← Matrix.mul_apply, ← List.prod_append, List.map_append, List.map_map, List.map_map]
        rfl
      let f : ι → ι → ι → K := fun x y z => -B ⁅b x, b y⁆ (b z)
      refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow D.L E.L ι) _
        (fun p => D.graph.stateSum f p.1 * E.graph.stateSum f p.2 *
          ∏ s, ((((D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr).map
            fun l : D.L ⊕ E.L => ρ s (b (Sum.elim p.1 p.2 l))).prod (i ⟨s, rfl⟩) (j ⟨s, rfl⟩)))
            fun c => ?_).trans ?_
      · have h1 := Diagram.stateSum_sum f D.graph E.graph (c ∘ Sum.inl) (c ∘ Sum.inr)
        have h2 : Sum.elim (c ∘ Sum.inl) (c ∘ Sum.inr) = c := Sum.elim_comp_inl_inr c
        rw [h2] at h1
        refine congrArg₂ (· * ·) h1 (Finset.prod_congr rfl fun s _ => ?_)
        change _ = ((((D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr).map
            fun l : D.L ⊕ E.L => ρ s (b (Sum.elim (c ∘ Sum.inl) (c ∘ Sum.inr) l))).prod _ _)
        rw [h2]
        rfl
      · simp_rw [h, Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
          mul_mul_mul_comm _ _ _ _

omit [DecidableEq S] in
/-- On strands, the value at the empty diagram is the identity. -/
theorem lieWeight_one :
    lieWeight B hB b hb (fun _ => Or.inl rfl) ρ (1 : TangleSpace K fun _ : S => .interval) = 1 := by
  ext i j
  refine (lieWeight_of hB b hb (fun _ => Or.inl rfl) ρ (TangleDiagram.empty S) (E := Empty)
    (fun x => x.elim (fun v => v.1) id) (fun e => e.elim) (fun x => x.elim (fun v => v.1.elim)
      fun l => l.elim) i j).trans ?_
  rw [Fintype.sum_unique]
  refine (one_mul _).trans ?_
  refine (Finset.prod_congr rfl fun s _ => skeletonValue_interval i j (s := s) rfl _).trans ?_
  change ∏ s, (1 : Matrix (n s) (n s) K) (i ⟨s, rfl⟩) (j ⟨s, rfl⟩) = _
  simp_rw [Matrix.one_apply]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

end strands

section interval

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The value at a chord on one interval is the matrix of the Casimir element. -/
theorem lieWeight_chord (ρ : L →ₗ⁅K⁆ Matrix m m K)
    (i j : {s // (fun _ : Unit => SiteKind.interval) s = .interval} → m) :
    lieWeight B hB b hb (fun _ => Or.inl rfl) (fun _ => ρ)
        (TangleSpace.of K _ (SmallDiagram.strandChord () ())) i j =
      (∑ a, ρ (b a) * ρ (b a)) (i ⟨(), rfl⟩) (j ⟨(), rfl⟩) := by
  rw [lieWeight_strandChord, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => (Fintype.prod_unique _).trans ?_
  rw [if_pos (Subsingleton.elim _ _)]
  exact skeletonValue_interval (κ := fun _ : Unit => .interval) (n := fun _ => m) i j (s := ())
    rfl _

end interval

section circle

variable {m : Type*} [Fintype m] [DecidableEq m] (ρ : L →ₗ⁅K⁆ Matrix m m K)

/-- The value at a diagram on one circle. -/
theorem lieWeight_circle {E : Type*} [Fintype E] [DecidableEq E] (D : TangleDiagram Unit)
    (q : HalfEdge D.V D.L → E) (hq : Function.Surjective q)
    (hq' : ∀ x y, q x = q y ↔ y = x ∨ y = D.graph.pair x)
    (i j : {s // (fun _ : Unit => SiteKind.circle) s = .interval} → m) :
    lieWeight B hB b hb (fun _ => Or.inr rfl) (fun _ => ρ) (TangleSpace.of K _ D) i j =
      ∑ c : E → ι, (∏ v, -B ⁅b (c (q (.inl (v, 0)))), b (c (q (.inl (v, 1))))⁆
        (b (c (q (.inl (v, 2)))))) *
          (((D.legs ()).map fun l => ρ (b (c (q (.inr l))))).prod).trace := by
  rw [lieWeight_of hB b hb (fun _ => Or.inr rfl) (fun _ => ρ) D q hq hq' i j]
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  rw [Fintype.prod_unique]
  exact skeletonValue_circle (κ := fun _ : Unit => .circle) (n := fun _ => m) i j (s := ()) rfl _

/-- On one circle the weight system extends that of chord diagrams. -/
theorem lieWeight_ofChordSpace (x : ChordDiagram.Space K 1)
    (i j : {s // (fun _ : Unit => SiteKind.circle) s = .interval} → m) :
    lieWeight B hB b hb (fun _ => Or.inr rfl) (fun _ => ρ) (ofChordSpace K x) i j =
      ChordDiagram.lieWeightSystem B hB b hb
        (lieEquivMatrix'.symm.toLieHom.comp ρ) 1 x := by
  let F : ClosedSpace K →ₗ[K] K := Matrix.entryLinearMap K K i j ∘ₗ
    lieWeight B hB b hb (fun _ => Or.inr rfl) (fun _ => ρ)
  have hF (x) : F x = lieWeight B hB b hb (fun _ => Or.inr rfl) (fun _ => ρ) x i j := rfl
  suffices h : F ∘ₗ ofChordSpace K = ChordDiagram.lieWeightSystem B hB b hb
      (lieEquivMatrix'.symm.toLieHom.comp ρ) 1 from LinearMap.congr_fun h x
  refine ChordDiagram.Space.hom_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  have hs : (ChordDiagram.flat w).toFinset = (w 0).toFinset := by
    ext a
    simp [ChordDiagram.mem_flat]
  rw [LinearMap.comp_apply, ofChordSpace_of_mk,
    ChordDiagram.LieWeightSystemSanity.lieWeightSystem_of, ChordDiagram.lieStateSum_eq b _ w hs]
  have hc := count_eq_two_of_isCode hw
  let q : HalfEdge (Fin 0) (Fin (w 0).length) → (w 0).toFinset := fun x =>
    x.elim (fun v => v.1.elim0) fun l => ⟨(w 0).get l, List.mem_toFinset.2 ((w 0).get_mem l)⟩
  have hq : Function.Surjective q := by
    rintro ⟨a, ha⟩
    obtain ⟨l, rfl⟩ := List.mem_iff_get.1 (List.mem_toFinset.1 ha)
    exact ⟨.inr l, rfl⟩
  have hq' : ∀ x y, q x = q y ↔ y = x ∨ y = (chordTangle (w 0) hc).graph.pair x := by
    rintro (⟨v, _⟩ | l) (⟨v', _⟩ | l')
    · exact v.elim0
    · exact v.elim0
    · exact v'.elim0
    · have h := chordPartner_spec hc l l'
      refine ⟨fun e => ?_, ?_⟩
      · by_cases hl : l' = l
        · exact Or.inl (congrArg Sum.inr hl)
        · exact Or.inr (congrArg Sum.inr (h.2 ⟨hl, (congrArg Subtype.val e).symm⟩).symm)
      · rintro (e | e)
        · rw [e]
        · exact Subtype.ext (h.1 (Sum.inr.inj e).symm).2.symm
  rw [hF, lieWeight_circle hB b hb ρ (chordTangle (w 0) hc) q hq hq' i j]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ChordDiagram.traceProd, Fin.prod_univ_one]
  refine (one_mul _).trans ?_
  rw [← Matrix.trace_toLin'_eq]
  refine congrArg _ ((map_list_prod (Matrix.toLinAlgEquiv' (R := K) (n := m)) _).trans
    (congrArg _ ?_))
  rw [List.map_map, ChordDiagram.stateOps]
  refine Eq.trans (List.map_congr_left fun l _ => ?_)
    (List.map_map.symm.trans (congrArg (List.map _) (List.map_get_finRange (w 0))))
  change _ = if h : (w 0).get l ∈ (w 0).toFinset then
    (lieEquivMatrix'.symm.toLieHom.comp ρ) (b (c ⟨_, h⟩)) else 1
  rw [dif_pos (List.mem_toFinset.2 ((w 0).get_mem l))]
  rfl

/-- The value at the empty diagram on one circle is the dimension of the representation. -/
theorem lieWeight_empty_circle
    (i j : {s // (fun _ : Unit => SiteKind.circle) s = .interval} → m) :
    lieWeight B hB b hb (fun _ => Or.inr rfl) (fun _ => ρ)
      (TangleSpace.of K _ (TangleDiagram.empty Unit)) i j = Fintype.card m := by
  rw [lieWeight_circle hB b hb ρ (TangleDiagram.empty Unit) (E := Empty)
    (fun x => x.elim (fun v => v.1) id) (fun e => e.elim) (fun x => x.elim (fun v => v.1.elim)
      fun l => l.elim) i j, Fintype.sum_unique]
  exact (one_mul _).trans Matrix.trace_one

/-- The value at a tripod on one circle. -/
theorem lieWeight_tripod (i j : {s // (fun _ : Unit => SiteKind.circle) s = .interval} → m) :
    lieWeight B hB b hb (fun _ => Or.inr rfl) (fun _ => ρ)
        (TangleSpace.of K _ SmallDiagram.tripod) i j =
      ∑ c : Fin 3 → ι, -B ⁅b (c 0), b (c 1)⁆ (b (c 2)) *
        (ρ (b (c 0)) * (ρ (b (c 1)) * ρ (b (c 2)))).trace := by
  have h : ∀ x y : HalfEdge Unit (Fin 3), Sum.elim Prod.snd id x = Sum.elim Prod.snd id y ↔
      y = x ∨ y = Diagram.pair (V := Unit) (L := Fin 3) SmallDiagram.tripod.graph x := by decide
  rw [lieWeight_circle hB b hb ρ SmallDiagram.tripod (Sum.elim Prod.snd id)
    (fun e => ⟨.inr e, rfl⟩) h]
  refine Finset.sum_congr rfl fun c _ => congrArg₂ (· * ·) (Fintype.prod_unique (ι := Unit) _) ?_
  change (ρ (b (c 0)) * (ρ (b (c 1)) * (ρ (b (c 2)) * 1))).trace = _
  rw [mul_one]

end circle

section values

open ChordDiagram.LieWeightSystemSanity

private theorem sum_three {α M : Type*} [Fintype α] [AddCommMonoid M] (f : (Fin 3 → α) → M) :
    ∑ c, f c = ∑ x, ∑ y, ∑ z, f ![x, y, z] := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
  refine Finset.sum_congr rfl fun z _ => congrArg f ?_
  ext k
  fin_cases k <;> rfl

/-- For the matrices of size two with half of the trace as the form, a tripod on a circle has the
value `24`. -/
theorem lieWeight_tripod_eq (i j : {s // (fun _ : Unit => SiteKind.circle) s = .interval} → Fin 2) :
    lieWeight halfTrace halfTrace_lieInvariant pauli halfTrace_pauli (fun _ => Or.inr rfl)
      (fun _ => LieHom.id) (TangleSpace.of ℂ _ SmallDiagram.tripod) i j = 24 := by
  rw [lieWeight_tripod, sum_three]
  simp only [LieHom.coe_id, id, Fin.sum_univ_four, pauli_apply, Ring.lie_def, halfTrace]
  simp [Matrix.trace, Fin.sum_univ_two]
  linear_combination -24 * Complex.I_sq

end values

end Published3.LieWeight

end
