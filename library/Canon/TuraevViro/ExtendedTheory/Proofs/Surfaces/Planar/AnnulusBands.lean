/-
The band along the circles and the straight arc of an annulus.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AnnulusRimValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidTurnsRim
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TurnsRim
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.BraidBands
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.TwistUnion

/-!
# The band of the annulus

On an annulus cut through its circles and the arcs of the twist, a band along the circles and the
straight arc has the subdivided rim of the tree with the outer circle at the root and one branch
to the inner circle: the outer circle, the arc inwards, the inner circle and the arc back.

## Main results

* `ShortProofs.TuraevViroExtended.IsTwistOrdered.exists_annulusRim`: **the rim.**
* `ShortProofs.TuraevViroExtended.IsTwistOrdered.exists_isAnnulusValue`: **the values.**
-/

open CategoryTheory MonoidalCategory TensorCat StringNet
open Function Set BordismB TuraevViro TuraevViro.Surfaces ShortProofs.TuraevViroExtended
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {S : BordismB circle circle} {κ : Type} {q : κ → (circle.sum circle.reverse).carrier}
  {γ : Fin 2 → ℝ → S.bendIn.carrier} {n : ℕ} {hN : 2 < n + 1}
  {U : SurfaceTriangulation false S.bendIn q}
  {φ : Fin (2 * (n + 1)) → Fin U.triangulation.numVertices}
  {v : Fin 2 → ℕ → Fin U.triangulation.numVertices}
  {z : Fin U.triangulation.numVertices → ℂ}
  {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The rim of the annulus.**  With the straight arc as the path `2` and the outer and the inner
circle as the paths `1` and `0`, a band along the straight arc has the rim of one branch from the
outer circle, and its two discs are those at the outer and at the inner marked point. -/
theorem IsTwistOrdered.exists_annulusRim (hord : IsTwistOrdered z hN φ v)
    (hcut : IsCutThrough U annulusLoops γ (n + 1) φ v)
    (hap : IsApart φ v (fun _ => 1) fun _ => 0) (hstr : IsStraight U.triangulation z)
    (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
      (U.triangulation.IsPositiveOrdering S.bendIn.orientation ![a, b, c] ↔ 0 < area z a b c))
    (e : κ ≃ Fin 2) (hq : ∀ x, q x = annulusLoops (e x) 0)
    {Y : κ → Center C} {Rm ι : Type} {Sh : BandShape C Rm ι}
    {j : Rm → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart} {σ : ι → κ}
    (hband : IsBandIn Sh U.closure.toMap U.closure.orientation U.closure.base (U.closure.colours Y)
      (spineEdges U φ v {0}) j (fun i => Sum.inr (σ i))) :
    ∃ (pair : Rm → Rm) (root : Rm) (A C₀ C₁ : List Rm) (c₀ c₁ : ι),
      IsSubdividedRim Sh pair root (.leaf (.spike (.leaf .nil) .nil)) [A] [c₀, c₁]
        [C₀, A, C₁, (A.map pair).reverse] ∧
      (j root).1 = (φ (finProdFinEquiv (0, 0)), φ (finProdFinEquiv (0, stepSucc 0))) ∧
      (A.map j).map (fun d => d.1) =
        (List.ofFn fun a : Fin (n + 1) => (v 0 (a + 1), v 0 a)).reverse ∧
      (C₀.map j).map (fun d => d.1) = (List.ofFn fun a : Fin (n + 1) =>
        (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a)))) ∧
      (C₁.map j).map (fun d => d.1) = (List.ofFn fun a : Fin (n + 1) =>
        (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev)))) ∧
      (∀ b, pair b ≠ b → U.closure.toMap.flip (j b) = j (pair b)) ∧
      (∀ b, pair b = b →
        U.closure.colours Y (U.closure.toMap.face (U.closure.toMap.flip (j b))) ≠ none) ∧
      σ c₀ = e.symm 0 ∧ σ c₁ = e.symm 1 := by
  obtain ⟨P, hP', hT⟩ := hord.exists_twistTurns hcut hap hstr hP
  have hnone : ∀ f, U.closure.colours Y f = none ↔ f ∈ range Sum.inl := fun f => by
    rw [← setOf_colours_eq_none U.closure Y]
    rfl
  have hnot : ∀ f : U.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle ⊕ κ,
      f ∈ range Sum.inl ↔ ¬ ∃ i, f = Sum.inr i := by
    rintro (t | i) <;> simp
  have hside := hord.discOnLeft_iff hN hcut hap hstr hP
  have h0 := IsCutThrough.not_discOnLeft hcut isCircleLoops_annulusLoops hN (j := 0)
    fun h => absurd ((hside 0).1 h) (by decide)
  -- no disc along the arc
  have hdisc : ∀ d i, U.closure.toMap.face d = Sum.inr i →
      d.1.1 ∈ range φ ∧ d.1.2 ∈ range φ := fun d i hd => by
    obtain ⟨j', a, h | h⟩ := hcut.exists_step_of_onCircles isCircleLoops_annulusLoops n.succ_pos
      ((onCircles_pair_iff d).2 (Or.inl ⟨i, hd⟩))
    · exact ⟨⟨_, (congrArg Prod.fst h).symm⟩, ⟨_, (congrArg Prod.snd h).symm⟩⟩
    · exact ⟨⟨_, (congrArg Prod.fst h).symm⟩, ⟨_, (congrArg Prod.snd h).symm⟩⟩
  have harc : ∀ (d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart)
      (a : Fin (n + 1)), d.1 = (v 0 a, v 0 (a + 1)) ∨ d.1 = (v 0 (a + 1), v 0 a) →
      U.closure.toMap.face d ∈ range Sum.inl := by
    intro d a hd
    rw [hnot]
    rintro ⟨i, hi⟩
    obtain ⟨h1, h2⟩ := hdisc d i hi
    have hboth : v 0 a ∈ range φ ∧ v 0 (a + 1) ∈ range φ := by
      rcases hd with e | e <;> rw [e] at h1 h2
      exacts [⟨h1, h2⟩, ⟨h2, h1⟩]
    rcases Nat.eq_zero_or_pos (a : ℕ) with h | h
    · exact hap.notMem_range 0 (a + 1) (Nat.succ_pos _) (by omega) hboth.2
    · exact hap.notMem_range 0 a h a.2 hboth.1
  have hswap : ∀ d, (U.closure.toMap.flip d).1 = d.1.swap := fun _ => rfl
  have hedge : ∀ d, U.closure.toMap.edge (U.closure.toMap.flip d) = U.closure.toMap.edge d :=
    fun d => U.closure.toMap.edge_flip_eq d
  let p : Fin 3 → Fin (n + 1) → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart :=
    fun i => P i.castSucc
  -- the spine of the straight arc
  have hΓ : ∀ d, U.closure.toMap.edge d ∈ spineEdges U φ v {0} ↔
      ∃ i a, d = p i a ∨ d = U.closure.toMap.flip (p i a) := by
    intro d
    constructor
    · intro hd
      rcases edge_mem_spineEdges.1 hd with ⟨j', a, h⟩ | ⟨i', hi', a, ha, h⟩
      · obtain rfl | rfl : j' = 0 ∨ j' = 1 := by fin_cases j' <;> simp
        · exact ⟨1, a, h.imp (fun h => Subtype.ext (h.trans (hP' a).2.1.symm))
            fun h => Subtype.ext (h.trans (congrArg Prod.swap (hP' a).2.1).symm)⟩
        · refine ⟨0, a.rev, h.symm.imp (fun h => Subtype.ext (h.trans ?_))
            fun h => Subtype.ext (h.trans ?_)⟩
          · refine Eq.trans ?_ (hP' a.rev).1.symm
            rw [Fin.rev_rev]
          · refine Eq.trans ?_ (congrArg Prod.swap (hP' a.rev).1).symm
            rw [Fin.rev_rev, Prod.swap_prod_mk]
      · obtain rfl := Finset.mem_singleton.1 hi'
        exact ⟨2, ⟨a, ha⟩, h.imp (fun h => Subtype.ext (h.trans (hP' ⟨a, ha⟩).2.2.1.symm))
          fun h => Subtype.ext (h.trans (congrArg Prod.swap (hP' ⟨a, ha⟩).2.2.1).symm)⟩
    · rintro ⟨i, a, hd⟩
      have : (p i a).edge ∈ spineEdges U φ v {0} := edge_mem_spineEdges.2 (by
        fin_cases i
        exacts [Or.inl ⟨1, a.rev, Or.inr (hP' a).1⟩, Or.inl ⟨0, a, Or.inl (hP' a).2.1⟩,
          Or.inr ⟨0, Finset.mem_singleton_self _, a, a.2, Or.inl (hP' a).2.2.1⟩])
      rcases hd with rfl | rfl
      exacts [this, (hedge _).symm ▸ this]
  have hinj : Function.Injective fun x : Fin 3 × Fin (n + 1) × Bool =>
      cond x.2.2 (p x.1 x.2.1) (U.closure.toMap.flip (p x.1 x.2.1)) := fun x y h' => by
    have := hT.injective (a₁ := (x.1.castSucc, x.2)) (a₂ := (y.1.castSucc, y.2)) h'
    exact Prod.ext (Fin.castSucc_injective _ (Prod.ext_iff.1 this).1) (Prod.ext_iff.1 this).2
  have hsub : spineEdges U φ v {0} ⊆ spineEdges U φ v Finset.univ := fun e' ⟨d, hd, h⟩ =>
    ⟨d, hd, h.imp_right fun ⟨i', _, a, ha, h⟩ => ⟨i', Finset.mem_univ _, a, ha, h⟩⟩
  have hoff : ∀ a, U.closure.toMap.edge (P 3 a) ∉ spineEdges U φ v {0} ∧
      U.closure.toMap.edge (U.closure.toMap.flip (P 3 a)) ∉ spineEdges U φ v {0} := by
    intro a
    have : U.closure.toMap.edge (P 3 a) ∉ spineEdges U φ v {0} := fun he => by
      obtain ⟨i, b, e | e⟩ := (hΓ _).1 he
      · have := congrArg (·.1) (hT.injective (a₁ := (3, a, true)) (a₂ := (i.castSucc, b, true)) e)
        fin_cases i <;> simp at this
      · have := congrArg (·.1) (hT.injective (a₁ := (3, a, true)) (a₂ := (i.castSucc, b, false)) e)
        fin_cases i <;> simp at this
    exact ⟨this, (hedge _).symm ▸ this⟩
  obtain ⟨t₁, t₂, t₃, t₄⟩ := hT.next_first
  obtain ⟨u₁, u₂, u₃, u₄⟩ := hT.next_second
  -- a circle is based at its end
  have hbase : ∀ i ∈ [(1 : Fin 3), 0], ∀ a,
      U.closure.base.1 (U.closure.toMap.face (U.closure.toMap.flip (p i a))) =
        U.closure.toMap.flip (p i a) → a = Fin.last n := by
    intro i hi a hb
    obtain ⟨x, hx⟩ : ∃ x, U.closure.toMap.face (U.closure.toMap.flip (p i a)) = Sum.inr x := by
      refine not_not.1 fun h => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact (hnot _).1 ((hnot _).2 h) ((h0 a).1 _ (congrArg Prod.swap (hP' a).2.1))
      · exact h ((hside 1).2 rfl _ _ (congrArg Prod.swap (hP' a).1))
    rw [hx] at hb
    have hv : (p i a).1.2 = φ (finProdFinEquiv (e x, (0 : Fin (n + 1)))) :=
      (congrArg (fun d => d.1.1) hb).symm.trans ((U.closure.vert_discBase x).trans
        (hcut.marked_eq n.succ_pos (hq x)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · erw [(hP' a).2.1] at hv
      have h1 : ((a : ℕ) + 1) % (n + 1) = 0 :=
        congrArg Fin.val (hcut.eq_of_circle_eq hv).2
      ext
      rw [Fin.val_last]
      rcases Nat.lt_or_ge ((a : ℕ) + 1) (n + 1) with h | h
      · rw [Nat.mod_eq_of_lt h] at h1
        omega
      · omega
    · erw [(hP' a).1] at hv
      rw [← Fin.rev_rev a, (hcut.eq_of_circle_eq hv).2, Fin.rev_zero]
  obtain ⟨pair, root, arcs, segs, c, hR, hsegs, has, hroot, hpair, hpair', hc⟩ :=
    hband.exists_pathRim p hinj hΓ
      (T := .leaf (.spike (.leaf .nil) .nil))
      (w := [(1, true), (2, false), (0, true), (2, true)]) (la := [(2, false)]) (lc := [1, 0])
      (s₀ := (1, true)) (.leaf (.spike (.leaf .nil) .nil)) (by simp) (by decide) (by decide)
      (fun i a => (hnone _).2 (by
        fin_cases i
        · exact (hnot _).2 (IsCutThrough.not_backward_of_discOnLeft hcut hN ((hside 1).2 rfl)
            (hP' a).1)
        · exact (hnot _).2 ((h0 a).2 _ (hP' a).2.1)
        · exact harc _ a (Or.inl (hP' a).2.2.1)))
      (fun i a => (hnone _).trans (by
        fin_cases i
        · exact iff_of_false (fun h => (hnot _).1 h ((hside 1).2 rfl _ _
            (congrArg Prod.swap (hP' a).1))) (by decide)
        · exact iff_of_false (fun h => (hnot _).1 h ((h0 a).1 _ (congrArg Prod.swap (hP' a).2.1)))
            (by decide)
        · exact iff_of_true (harc _ a (Or.inr (congrArg Prod.swap (hP' a).2.2.1))) (by decide)))
      (fun i a => (hT.inner i.castSucc a).imp (IsNextIn.mono hsub) (IsNextIn.mono hsub))
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨u₄.mono hsub, t₄.mono hsub⟩)
      (by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        refine ⟨?_, ?_, ?_⟩ <;> simp only [pathStart, pathStop, cond_true, cond_false,
          CombinatorialMapB.flip_flip]
        exacts [u₂.trans hsub (hoff _).2 u₃, t₁.mono hsub, t₂.trans hsub (hoff _).1 t₃])
      rfl
      (by
        intro s hs
        obtain rfl : s = (2, true) := by simpa using hs.symm
        exact u₁.mono hsub)
      hbase
  have hdiscs : ∀ i ∈ [(1 : Fin 3), 0], ∀ l : Fin 2,
      (U.closure.toMap.flip (p i (Fin.last n))).1.1 = φ (finProdFinEquiv (l, (0 : Fin (n + 1)))) →
      σ (c i) = e.symm l := fun i hi l hl => by
    have hf := (hc i hi (Fin.last n)).symm
    refine Sum.inr_injective (hf.symm.trans ?_)
    rw [U.closure.disc_vertex_inj _ (U.closure.base.1 (Sum.inr (e.symm l))) (σ (c i)) (e.symm l)
      hf (U.closure.base.2 _) ?_]
    · exact U.closure.base.2 _
    · rw [hl]
      exact ((U.closure.vert_discBase _).trans ((hcut.marked_eq n.succ_pos (hq _)).trans
        (by rw [e.apply_symm_apply]; rfl))).symm
  have hs : stepSucc (Fin.last n) = (0 : Fin (n + 1)) := Fin.ext (Nat.mod_self _)
  simp only [List.map_cons, List.map_nil] at hR
  have hshape : ∀ {segs arcs cs : List (List Rm)},
      TreeShape.IsSegmentWord (fun A => (A.map pair).reverse) (.leaf (.spike (.leaf .nil) .nil))
          segs arcs cs →
        ∃ C₀ A C₁, segs = [C₀, A, C₁, (A.map pair).reverse] ∧ arcs = [A] := by
    intro segs arcs cs h'
    cases h' with
    | leaf h₁ =>
      cases h₁ with
      | spike h₂ h₃ =>
        cases h₂ with
        | leaf h₄ =>
          cases h₄
          cases h₃
          exact ⟨_, _, _, rfl, rfl⟩
  obtain ⟨C₀, A, C₁, rfl, rfl⟩ := hshape hR.segWord
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsegs has
  refine ⟨pair, root, A, C₀, C₁, c 1, c 0, hR, ?_, ?_, ?_, ?_, hpair, hpair', ?_, ?_⟩
  · rw [hroot]
    exact (hP' 0).2.1
  · rw [has]
    simp only [pathDarts, cond_false, List.map_reverse, List.map_ofFn]
    congr 2
    funext a
    exact (hswap _).trans (congrArg Prod.swap (hP' a).2.2.1)
  · rw [hsegs.1]
    simp only [pathDarts, cond_true, List.map_ofFn]
    congr 1
    funext a
    exact (hP' a).2.1
  · rw [hsegs.2.2.1]
    simp only [pathDarts, cond_true, List.map_ofFn]
    congr 1
    funext a
    exact (hP' a).1
  · refine hdiscs 1 List.mem_cons_self 0 ?_
    rw [hswap]
    erw [(hP' (Fin.last n)).2.1]
    rw [hs]
    rfl
  · refine hdiscs 0 (List.mem_cons_of_mem _ List.mem_cons_self) 1 ?_
    rw [hswap]
    erw [(hP' (Fin.last n)).1]
    rw [Fin.rev_last]
    rfl

section Values

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] [Fintype κ]
  {c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier}

open Classical in
/-- **The values of the annulus.**  Along the straight arc, the outer circle and the inner circle
every nonzero state with colours a simple object and its dual is a nonzero multiple of the
coevaluation. -/
theorem IsTwistOrdered.exists_isAnnulusValue (hord : IsTwistOrdered z hN φ v)
    (e : κ ≃ Fin 2) (hq : ∀ x, q x = annulusLoops (e x) 0)
    (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, twistArc i t = annulusModel c (γ i t))
    (hends : ∀ i, γ i 0 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 1 0) ∧
      γ i 1 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 0 0))
    (hcut : IsCutThrough U annulusLoops γ (n + 1) φ v) (hstr : IsStraight U.triangulation z)
    (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
      (U.triangulation.IsPositiveOrdering S.bendIn.orientation ![a, b, c] ↔ 0 < area z a b c))
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (r : {r : TensorCat.SimpleClass C → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {w : k} (hw : w ≠ 0) (Y : κ → Center C) {x₀ : DrinfeldCenter C}
    (a : (Y (e.symm 0) : DrinfeldCenter C) ≅ x₀)
    (b : (Y (e.symm 1) : DrinfeldCenter C) ≅ (HasRightDual.rightDual x₀ : DrinfeldCenter C))
    (hx : ∀ g : (HasRightDual.rightDual x₀ : DrinfeldCenter C) ⟶ HasRightDual.rightDual x₀,
      ∃ t : k, g = t • 𝟙 _)
    (x : LinearMap.range (U.closure.projector k Y r)) (hx₀ : x ≠ 0) :
    ∃ (Q : Fin 3 → List U.triangulation.complex.toPreAbstractSimplicialComplex.Dart) (c₀ : k),
      (Q 0).map (·.1) = (List.ofFn fun a : Fin (n + 1) => (v 0 (a + 1), v 0 a)).reverse ∧
      (Q 1).map (·.1) = (List.ofFn fun a : Fin (n + 1) =>
        (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a)))) ∧
      (Q 2).map (·.1) = (List.ofFn fun a : Fin (n + 1) =>
        (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev)))) ∧
      c₀ ≠ 0 ∧
      IsAnnulusValue r w U.closure Y (spineEdges U φ v {0}) (e.symm 0) (e.symm 1) a b Q x c₀ := by
  obtain ⟨hfull, hs⟩ := isSphereSpine_twist e hγ hends hN hcut 0
  have hap := isApart_twist hγ hends n.succ_pos hcut
  obtain ⟨Rm, _, Sh, j, hband, hsv⟩ := exists_isBandIn_of_spine U.closure k hdim hs Y
  obtain ⟨pair, root, A, C₀, C₁, c₀, c₁, hR, -, hA, hC₀, hC₁, hpair, hpair', h₀, h₁⟩ :=
    hord.exists_annulusRim hcut hap hstr hP e hq (σ := id) hband
  obtain rfl : c₀ = e.symm 0 := h₀
  obtain rfl : c₁ = e.symm 1 := h₁
  rw [← setOf_colours_eq_none U.closure Y] at hfull
  obtain ⟨t, ht, hv⟩ := hband.exists_isAnnulusValue (a := a) (q := b) hdim hsv hfull
    hs.component_eq hs.eulerChar hs.joined hpair hpair' hw hR hx x hx₀
  exact ⟨_, t, hA, hC₀, hC₁, ht, hv⟩

end Values

end ShortProofs.TuraevViroExtended

end
