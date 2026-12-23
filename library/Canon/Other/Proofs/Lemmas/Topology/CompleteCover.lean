import Canon.Other.Proofs.Lemmas.Topology.HoleSystem
import Canon.Other.Proofs.Lemmas.Topology.GateWords
import Canon.Other.Proofs.Lemmas.Topology.GaugeMonodromy
import Canon.Other.Proofs.Lemmas.Topology.PieceGenerators

/-!
# A cover along a complete graph

Let a space be covered by open simply connected sets, any two of which meet in a path connected
set and no three of which meet. Fix one of them. For any two of them there is then the loop that
goes out into the first and comes back from the second through their intersection. These loops
generate the fundamental group, with no relation but that those of the fixed set are trivial, and
a loop through three of the sets in turn is the product of three of them.

## Main results

* `Canon.exists_transitions_of_cover`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk trans_assoc trans_symm symm_trans refl_trans trans_refl)

namespace Canon

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- In a space covered along a complete graph the transitions from the base point through two of
the sets generate the fundamental group freely, up to those of the fixed set, and a loop through
three sets in turn is a product of three transitions. -/
theorem exists_transitions_of_cover {P : ι → Set X} (hP : ∀ i, IsOpen (P i))
    (hcov : ∀ x, ∃ i, x ∈ P i) (hsc : ∀ i, IsSimplyConnected (P i))
    (hmeet : ∀ i j, i ≠ j → IsPathConnected (P i ∩ P j))
    (htriple : ∀ i j k, ∀ x ∈ P i, x ∈ P j → x ∈ P k → i = j ∨ j = k ∨ i = k)
    {o : ι} {x₀ : X} (hx₀ : x₀ ∈ P o) :
    IsPathConnected (univ : Set X) ∧ ∃ t : ι → ι → FundamentalGroup X x₀,
      (∀ i, t i i = 1) ∧ (∀ i j, t j i = (t i j)⁻¹) ∧ (∀ i, t o i = 1) ∧
      Subgroup.closure (range fun q : ι × ι => t q.1 q.2) = ⊤ ∧
      (∀ {H : Type} [Group H] (a : ι → ι → H), (∀ i, a i i = 1) → (∀ i j, a j i = (a i j)⁻¹) →
        (∀ i, a o i = 1) → ∃ ψ : FundamentalGroup X x₀ →* H, ∀ i j, ψ (t i j) = a i j) ∧
      ∀ {i j k : ι} {a b c : X} (α : Path a b) (β : Path b c) (γ : Path c a),
        range α ⊆ P i → range β ⊆ P j → range γ ⊆ P k →
          IsLoopClass (t k i * t j k * t i j) (mk ((α.trans β).trans γ)) := by
  classical
  have hne : ∀ i j, (P i ∩ P j).Nonempty := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · rw [inter_self]
      exact (hsc i).isPathConnected.nonempty
    · exact (hmeet i j h).nonempty
  choose m hmi hmj using hne
  let c : ι → X := fun i => if i = o then x₀ else m o i
  have hco : ∀ i, c i ∈ P o := fun i => by
    by_cases h : i = o <;> simp [c, h, hx₀, hmi]
  have hci : ∀ i, c i ∈ P i := fun i => by
    by_cases h : i = o <;> simp [c, h, hx₀, hmj]
  have hspoke : ∀ i {a b : X}, a ∈ P i → b ∈ P i → ∃ q : Path a b, range q ⊆ P i :=
    fun i {a b} ha hb => ⟨((hsc i).isPathConnected.joinedIn a ha b hb).somePath,
      range_subset_iff.2 (JoinedIn.somePath_mem _)⟩
  choose q hq using fun i => @hspoke i
  have hsame : ∀ i {a b : X} (α β : Path a b), range α ⊆ P i → range β ⊆ P i → mk α = mk β :=
    fun i {a b} α β hα hβ => IsSimplyConnected.mk_eq_mk (hsc i) α β hα hβ
  -- the paths from the base point into the sets
  let out : ∀ i, Path x₀ (c i) := fun i => q o hx₀ (hco i)
  let F : ∀ i {a : X}, a ∈ P i → Path x₀ a := fun i a ha => (out i).trans (q i (hci i) ha)
  have hF : ∀ i {a b : X} (α : Path a b), range α ⊆ P i → ∀ (ha : a ∈ P i) (hb : b ∈ P i),
      (mk (F i ha)).trans (mk α) = mk (F i hb) := by
    intro i a b α hα ha hb
    simp only [F, Path.Homotopic.Quotient.mk_trans, trans_assoc]
    congr 1
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact hsame i _ _ (by rw [Path.trans_range]; exact union_subset (hq _ _ _) hα) (hq _ _ _)
  let T : ∀ i j {a : X}, a ∈ P i → a ∈ P j → Quotient x₀ x₀ := fun i j a hi hj =>
    (mk (F i hi)).trans (mk (F j hj)).symm
  have hT : ∀ i j {a b : X} (hi : a ∈ P i) (hj : a ∈ P j) (hi' : b ∈ P i) (hj' : b ∈ P j),
      T i j hi hj = T i j hi' hj' := by
    intro i j a b hi hj hi' hj'
    rcases eq_or_ne i j with rfl | h
    · simp only [T, trans_symm]
    obtain ⟨r, hr⟩ : ∃ r : Path a b, range r ⊆ P i ∩ P j :=
      ⟨((hmeet i j h).joinedIn a ⟨hi, hj⟩ b ⟨hi', hj'⟩).somePath,
        range_subset_iff.2 (JoinedIn.somePath_mem _)⟩
    simp only [T]
    rw [← hF i r (hr.trans inter_subset_left) hi hi', ← hF j r (hr.trans inter_subset_right) hj hj',
      quotient_trans_symm, trans_assoc, ← trans_assoc (mk r), trans_symm, refl_trans]
  have hglue : ∀ i j {a : X} (hi : a ∈ P i) (hj : a ∈ P j),
      mk (F i hi) = (T i j (hmi i j) (hmj i j)).trans (mk (F j hj)) := fun i j a hi hj => by
    rw [hT i j _ _ hi hj]
    simp only [T, trans_assoc, symm_trans, trans_refl]
  let t : ι → ι → FundamentalGroup X x₀ := fun i j =>
    FundamentalGroup.fromPath (T i j (hmi i j) (hmj i j))
  have htt : ∀ i, t i i = 1 := fun i => congrArg FundamentalGroup.fromPath (trans_symm _)
  have hinv : ∀ i j, t j i = (t i j)⁻¹ := fun i j => by
    refine eq_inv_of_mul_eq_one_left (?_ : FundamentalGroup.fromPath
      ((T i j (hmi i j) (hmj i j)).trans (T j i (hmi j i) (hmj j i))) = 1)
    rw [hT j i _ _ (hmj i j) (hmi i j)]
    simp only [T, trans_assoc]
    rw [← trans_assoc (Path.Homotopic.Quotient.symm _), symm_trans, refl_trans, trans_symm]
    rfl
  have hto : ∀ i, t o i = 1 := fun i => by
    refine congrArg FundamentalGroup.fromPath ((hT o i _ _ (hco i) (hci i)).trans ?_)
    have h1 : mk (F o (hco i)) = mk (out i) := hsame o _ _
      (by rw [Path.trans_range]; exact union_subset (hq _ _ _) (hq _ _ _)) (hq _ _ _)
    have h2 : mk (F i (hci i)) = mk (out i) := by
      simp only [F, Path.Homotopic.Quotient.mk_trans]
      rw [hsame i (q i (hci i) (hci i)) (Path.refl _) (hq _ _ _)
        (by rw [Path.refl_range]; exact singleton_subset_iff.2 (hci i)),
        Path.Homotopic.Quotient.mk_refl, trans_refl]
    show (mk (F o (hco i))).trans (mk (F i (hci i))).symm = _
    rw [h1, h2, trans_symm]
    rfl
  choose h hh using hcov
  refine ⟨⟨x₀, mem_univ _, fun {x} _ =>
    ⟨F (h x) (hh x), fun _ => mem_univ _⟩⟩, t, htt, hinv, hto, ?_, ?_, ?_⟩
  · -- generation
    set N := Subgroup.closure (range fun p : ι × ι => t p.1 p.2)
    have htN : ∀ i j, t i j ∈ N := fun i j => Subgroup.subset_closure ⟨(i, j), rfl⟩
    let p : ∀ a, Path x₀ a := fun a => F (h a) (hh a)
    refine eq_top_iff.2 fun z _ => ?_
    induction z using Path.Homotopic.Quotient.ind with | mk γ => ?_
    have hall := basedClass_mem_of_cover (p := p) (N := N.op) hP (fun i a b α hα => by
      have ha : a ∈ P i := α.source ▸ hα (mem_range_self 0)
      have hb : b ∈ P i := α.target ▸ hα (mem_range_self 1)
      show FundamentalGroup.fromPath (mk (((p a).trans α).trans (p b).symm)) ∈ N
      have e : mk (((p a).trans α).trans (p b).symm) =
          (T (h a) i (hmi _ _) (hmj _ _)).trans (T i (h b) (hmi _ _) (hmj _ _)) := by
        simp only [p, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
        rw [hglue (h a) i (hh a) ha, trans_assoc, trans_assoc, ← trans_assoc (mk (F i ha)),
          hF i α hα ha hb, hglue i (h b) hb (hh b)]
        simp only [trans_assoc, trans_symm, trans_refl]
      rw [e]
      exact N.mul_mem (htN i (h b)) (htN (h a) i))
      γ fun a _ => mem_iUnion.2 ⟨h a, hh a⟩
    rw [basedClass_loop] at hall
    have hp0 : MulOpposite.op (FundamentalGroup.fromPath (mk (p x₀))) ∈ N.op := by
      show FundamentalGroup.fromPath (mk (F (h x₀) (hh x₀))) ∈ N
      rw [hglue (h x₀) o (hh x₀) hx₀, hsame o (F o hx₀) (Path.refl x₀)
        (by rw [Path.trans_range]; exact union_subset (hq _ _ _) (hq _ _ _))
        (by rw [Path.refl_range]; exact singleton_subset_iff.2 hx₀),
        Path.Homotopic.Quotient.mk_refl, trans_refl]
      exact htN _ _
    have := mul_mem (mul_mem (inv_mem hp0) hall) hp0
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at this
    exact this
  · -- homomorphisms
    intro H _ a ha hai hao
    let g : ι → X → H := fun i x => a (h x) i
    have hg : ∀ i j x, x ∈ P i → x ∈ P j → g i x * (g j x)⁻¹ = a j i := by
      intro i j x hi hj
      rcases htriple i j (h x) x hi hj (hh x) with e | e | e
      · subst e
        rw [mul_inv_cancel, ha]
      · simp only [g, ← e, ha, inv_one, mul_one]
      · simp only [g, ← e, ha, one_mul]
        exact (hai i j).symm
    let L : LocalGauges X H ι :=
      { baseSet := P
        isOpen_baseSet := hP
        exists_mem := fun x => ⟨h x, hh x⟩
        gauge := g
        eventually_eq := fun i j x hx => by
          filter_upwards [((hP i).inter (hP j)).mem_nhds hx] with y hy
          rw [hg i j y hy.1 hy.2, hg i j x hx.1 hx.2] }
    have hhol : ∀ i {a b : X} (α : Path a b), range α ⊆ P i →
        L.holonomy (mk α) = (g i a)⁻¹ * g i b := by
      intro i a b α hα
      have := L.eq_mul_holonomy (γ := α) (φ := fun s => g i (α s)) fun s =>
        ⟨i, hα (mem_range_self s), Eventually.of_forall fun s' => by simp [L]⟩
      simp only [α.source, α.target] at this
      rw [this, inv_mul_cancel_left]
    have hgo : ∀ x, g o x = 1 := fun x => by
      show a (h x) o = 1
      rw [hai o (h x), hao, inv_one]
    have hFhol : ∀ i {b : X} (hb : b ∈ P i), L.holonomy (mk (F i hb)) = g i b := by
      intro i b hb
      have hc : g i (c i) = 1 := by
        show a (h (c i)) i = 1
        rcases htriple o i (h (c i)) (c i) (hco i) (hci i) (hh _) with e | e | e
        · rw [← e, hai o, hao, inv_one]
        · rw [← e, ha]
        · rw [← e, hao]
      rw [Path.Homotopic.Quotient.mk_trans, L.holonomy_trans, hhol o _ (hq _ _ _),
        hhol i _ (hq _ _ _), hgo, hgo, hc]
      simp
    refine ⟨MonoidHom.mk' (fun z : FundamentalGroup X x₀ => (L.holonomy z.toPath)⁻¹)
      fun z w => ?_, fun i j => ?_⟩
    · show (L.holonomy ((w.toPath).trans z.toPath))⁻¹ = _
      rw [L.holonomy_trans, mul_inv_rev]
    · show (L.holonomy (T i j (hmi i j) (hmj i j)))⁻¹ = _
      have hs : ∀ {u v : X} (w : Quotient u v), L.holonomy w.symm = (L.holonomy w)⁻¹ := fun w => by
        rw [eq_inv_iff_mul_eq_one, ← L.holonomy_trans, symm_trans, L.holonomy_refl]
      rw [L.holonomy_trans, hs, hFhol, hFhol, hg i j _ (hmi i j) (hmj i j), ← hai j i]
  · -- loops through three sets
    intro i j k a b d α β γ hα hβ hγ
    have hai : a ∈ P i := α.source ▸ hα (mem_range_self 0)
    have hbi : b ∈ P i := α.target ▸ hα (mem_range_self 1)
    have hbj : b ∈ P j := β.source ▸ hβ (mem_range_self 0)
    have hdj : d ∈ P j := β.target ▸ hβ (mem_range_self 1)
    have hdk : d ∈ P k := γ.source ▸ hγ (mem_range_self 0)
    have hak : a ∈ P k := γ.target ▸ hγ (mem_range_self 1)
    refine ⟨mk (F i hai), .inl (congrArg FundamentalGroup.fromPath ?_)⟩
    have e1 := (hF i α hα hai hbi).trans (hglue i j hbi hbj)
    have e2 := (hF j β hβ hbj hdj).trans (hglue j k hdj hdk)
    have e3 := (hF k γ hγ hdk hak).trans (hglue k i hak hai)
    show (T i j (hmi i j) (hmj i j)).trans ((T j k (hmi j k) (hmj j k)).trans
      (T k i (hmi k i) (hmj k i))) = _
    generalize T i j (hmi i j) (hmj i j) = u₁ at e1 ⊢
    generalize T j k (hmi j k) (hmj j k) = u₂ at e2 ⊢
    generalize T k i (hmi k i) (hmj k i) = u₃ at e3 ⊢
    simp only [Path.Homotopic.Quotient.mk_trans, ← trans_assoc]
    rw [e1]
    simp only [trans_assoc]
    rw [← trans_assoc (mk (F j hbj)), e2]
    simp only [trans_assoc]
    rw [← trans_assoc (mk (F k hdk)), e3]
    simp only [trans_assoc, trans_symm, trans_refl]

end Canon
