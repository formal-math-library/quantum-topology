import Canon.Published.CobordismCategory.LongCuts
import Canon.CobordismProgram.StructuredFamily.Sanity
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.CobordismProgram.LongManifold.Graph
import Canon.Lemmas.CobordismProgram.StructuredFamily.Support

/-!
# Tests for long manifolds with cuts

The definition is compared with the source's: submanifolds of `ℝ^q × ℝ × |Δ^l|_e` with a bundle
map, which submerse onto the line and the parameters at the cut, and lifts of the Gauss map through
`θ` among the bundle maps to `θ^*γ_d`. Framed lines have every number as a cut, a parabola all but
the height at which it turns, and a manifold of dimension `0` the heights that it misses. Cuts stay
everywhere or move up everywhere. The simplices of the diagonal are families with a chain of cuts;
an edge joins two cuts of a line, and the line with a parabola.
-/

namespace Published.CobordismCategory.LongCutsSanity

open CategoryTheory Bundle Opposite CobordismProgram CobordismProgram.StructuredFamilySanity
  CobordismProgram.LongManifold
open HigherBord hiding coordT coordS

open scoped Simplicial

noncomputable section

section General

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d q l m : ℕ}

/-- The long manifolds with a cut are those of the source: a family `M ⊆ ℝ^q × ℝ × |Δ^l|_e`,
proper over the line, with a bundle map `f` to `E`, and a smooth function `a` such that the family
submerses onto the line and the parameters at the points of height `a`. -/
theorem exists_longCut_iff {G : Set (GraphInf F E 1 l)} {a : ExtSimplex l → ℝ} :
    (∃ A : LongCut F E d q l, A.graph = G ∧ A.cut = a) ↔ ExtSimplex.IsSmooth a ∧
      ∃ (M : Set (Total q 1 l)) (f : verticalBundle M → TotalSpace F E),
        IsFamily d Set.univ M ∧ IsBundleMap F M f ∧ bundleGraph f = G ∧
          ∀ x ∈ M, x.2.1 0 = a x.2.2 → IsCutAt d M x := by
  have key : ∀ {x : Total q 1 l}, x.2.1 0 = a x.2.2 → x.2 = (fun _ => a x.2.2, x.2.2) :=
    fun h => Prod.ext (funext fun i => Subsingleton.elim 0 i ▸ h) rfl
  constructor
  · rintro ⟨A, rfl, rfl⟩
    obtain ⟨M, f, hM, hf, hG⟩ :=
      A.isFamily.exists_isFamily_of_support isOpen_univ fun z hz i hi =>
        A.coordinate_eq_zero z hz i (Nat.cast_le.2 hi)
    refine ⟨A.isSmooth_cut, M, f, hM, hf, hG, fun x hx hxa => ?_⟩
    refine (isRegularLevel_bundleGraph_iff hM.submersion f x.2).1 (fun z hz hzx => ?_) x hx rfl
    rw [hG] at hz ⊢
    refine A.transverse z hz ?_
    change z.1.1.2.1 0 = A.cut z.1.1.2.2
    rw [hzx, hxa]
  · rintro ⟨ha, M, f, hM, hf, rfl, hreg⟩
    refine ⟨⟨bundleGraph f, .of_isFamily hM hf rfl, fun z hz i hi => ?_, a, ha,
      fun z hz hza => ?_⟩, rfl, rfl⟩
    · exact isSupportedBelow_bundleGraph f z hz i (Nat.cast_le.1 hi)
    exact (isRegularLevel_bundleGraph_iff hM.submersion f z.1.1.2).2
      (fun x hx hxz => hreg x hx (by rw [hxz]; exact hza)) z hz rfl

/-- The long manifolds of `ℝ^∞ × ℝ` over a compact set of parameters lie in a finite stage. -/
theorem exists_forall_coordinate_eq_zero (A : LongCut F E d ⊤ l) {K : Set (ExtSimplex l)}
    (hK : IsCompact K) :
    ∃ q : ℕ, ∀ z ∈ A.graph, graphParam z ∈ K → ∀ i, q ≤ i → z.1.1.1 i = 0 := by
  refine hK.induction_on (p := fun K => ∃ q : ℕ, ∀ z ∈ A.graph, graphParam z ∈ K → ∀ i, q ≤ i →
    z.1.1.1 i = 0) ⟨0, fun _ _ h => h.elim⟩ (fun K L hKL ⟨q, hq⟩ => ⟨q, fun z hz h =>
      hq z hz (hKL h)⟩) (fun K L ⟨q, hq⟩ ⟨r, hr⟩ => ⟨max q r, fun z hz h i hi => h.elim
        (fun h => hq z hz h i ((le_max_left q r).trans hi))
        fun h => hr z hz h i ((le_max_right q r).trans hi)⟩) fun s _ => ?_
  obtain ⟨U, hU, hs, r, M, f, -, -, hG⟩ := A.isFamily s
  exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hs), r, fun z hz h =>
    isSupportedBelow_bundleGraph f z (hG.symm ▸ ⟨hz, h⟩)⟩

/-- A single long manifold with a cut in `ℝ^∞ × ℝ` is one of a finite stage. -/
theorem exists_longCut_top_iff {G : Set (GraphInf F E 1 0)} {a : ExtSimplex 0 → ℝ} :
    (∃ A : LongCut F E d ⊤ 0, A.graph = G ∧ A.cut = a) ↔
      ∃ (q : ℕ) (A : LongCut F E d q 0), A.graph = G ∧ A.cut = a := by
  constructor
  · rintro ⟨A, rfl, rfl⟩
    obtain ⟨q, hq⟩ := exists_forall_coordinate_eq_zero A Set.subsingleton_univ.isCompact
    exact ⟨q, ⟨A.graph, A.isFamily, fun z hz i hi => hq z hz trivial i (Nat.cast_le.1 hi), A.cut,
      A.isSmooth_cut, A.transverse⟩, rfl, rfl⟩
  · rintro ⟨q, A, rfl, rfl⟩
    exact ⟨⟨A.graph, A.isFamily, fun _ _ i hi => (ENat.natCast_ne_top i (top_le_iff.1 hi)).elim,
      A.cut, A.isSmooth_cut, A.transverse⟩, rfl, rfl⟩

/-- The order: on the same long manifolds the cut stays everywhere or moves up everywhere. -/
theorem le_iff (A B : LongCut F E d q l) :
    A ≤ B ↔ A.graph = B.graph ∧ (A.cut = B.cut ∨ ∀ s, A.cut s < B.cut s) := by
  have hc : ∀ A : LongCut F E d q l, Continuous A.cut := fun A => by
    obtain ⟨G, hG, hGA⟩ := A.isSmooth_cut
    exact (hG.continuous.comp continuous_subtype_val).congr hGA
  constructor
  · rintro ⟨hG, hle, ho⟩
    refine ⟨hG, ?_⟩
    have := ExtSimplex.preconnectedSpace l
    rcases isClopen_iff.1 ⟨isClosed_eq (hc A) (hc B), ho⟩ with h | h
    · exact .inr fun s => (hle s).lt_of_ne fun hs => (Set.ext_iff.1 h s).1 hs
    · exact .inl (funext fun s => (Set.ext_iff.1 h s).2 trivial)
  · rintro ⟨hG, h | h⟩
    · exact (LongCut.ext hG h).le
    · refine ⟨hG, fun s => (h s).le, ?_⟩
      convert isOpen_empty
      exact Set.eq_empty_of_forall_notMem fun s hs => (h s).ne hs

/-- The simplices of the diagonal: families over the `p`-simplex with a chain of `p + 1` cuts. -/
def simplexEquiv (p : ℕ) :
    (longCutSpace F E d q).obj (op ⦋p⦌) ≃ (Fin (p + 1) →o LongCut F E d q p) :=
  OrderHom.equivFunctor.symm

/-- A simplicial operator drops and repeats cuts and pulls the family back. -/
theorem simplexEquiv_map {p r : ℕ} (f : ⦋r⦌ ⟶ ⦋p⦌) (σ : (longCutSpace F E d q).obj (op ⦋p⦌))
    (i : Fin (r + 1)) :
    simplexEquiv r ((longCutSpace F E d q).map f.op σ) i =
      (simplexEquiv p σ (f.toOrderHom i)).pullback f.toOrderHom :=
  rfl

/-- A simplex of the diagonal is one family of long manifolds with cuts that stay or move up
everywhere from each to the next. -/
theorem exists_simplex_iff {p : ℕ} {G : Set (GraphInf F E 1 p)}
    {a : Fin (p + 1) → ExtSimplex p → ℝ} :
    (∃ σ : (longCutSpace F E d q).obj (op ⦋p⦌), ∀ i, (simplexEquiv p σ i).graph = G ∧
      (simplexEquiv p σ i).cut = a i) ↔
      (∀ i, ∃ A : LongCut F E d q p, A.graph = G ∧ A.cut = a i) ∧
        ∀ i j, i ≤ j → a i = a j ∨ ∀ s, a i s < a j s := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i => ⟨_, hσ i⟩, fun i j hij => ?_⟩
    have h := ((le_iff _ _).1 ((simplexEquiv p σ).monotone hij)).2
    rwa [(hσ i).2, (hσ j).2] at h
  · rintro ⟨hA, ha⟩
    choose A hG hc using hA
    refine ⟨(simplexEquiv p).symm ⟨A, fun i j hij => (le_iff _ _).2
      ⟨(hG i).trans (hG j).symm, ?_⟩⟩, fun i => ?_⟩
    · rw [hc, hc]
      exact ha i j hij
    · rw [Equiv.apply_symm_apply]
      exact ⟨hG i, hc i⟩

/-- The structures of the source: for `E = θ^*γ_d` the structures that keep each tangent vector,
in `ℝ^∞`, are the lifts through `θ` of the Gauss map of the family. -/
theorem exists_longCut_iff_exists_lift {Y : Type} [TopologicalSpace Y]
    (θ : C(Y, TopCat.infiniteGrassmannian d)) {M : Set (Total q 1 l)} {a : ExtSimplex l → ℝ}
    (e : ((Fin q → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] ℕ →₀ ℝ) (he : Function.Injective e) :
    (∃ (A : LongCut (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d q l)
      (f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)),
      A.graph = bundleGraph f ∧ A.cut = a ∧ ∀ v, TangentialFibre.vec (f v).snd = e v.1.2) ↔
      ExtSimplex.IsSmooth a ∧ IsFamily d Set.univ M ∧
        (∀ x ∈ M, x.2.1 0 = a x.2.2 → IsCutAt d M x) ∧
          ∃ g : M → Y, Continuous g ∧ ∀ x : M, (θ (g x)).1 = (verticalSpace M x.1).map e := by
  constructor
  · rintro ⟨A, f, hG, ha, hval⟩
    obtain ⟨hs, M', f', hM, hf, hG', hreg⟩ := exists_longCut_iff.1 ⟨A, hG, ha⟩
    have hMM : M' = M := Total.toInf_injective.image_injective (by
      rw [← image_bundleGraph f', hG', image_bundleGraph])
    subst hMM
    have hff : f' = f := funext fun v => bundleGraph_apply (hG'.symm ▸ ⟨v, rfl⟩)
    subst hff
    exact ⟨hs, hM, hreg, (exists_lift_iff_exists_isBundleMap θ hM e he).2 ⟨f', hf, hval⟩⟩
  · rintro ⟨hs, hM, hreg, hg⟩
    obtain ⟨f, hf, hval⟩ := (exists_lift_iff_exists_isBundleMap θ hM e he).1 hg
    obtain ⟨A, hA, ha⟩ := exists_longCut_iff.2 ⟨hs, M, f, hM, hf, rfl, hreg⟩
    exact ⟨A, f, hA, ha, hval⟩

end General

variable {l : ℕ}

/-- The framed line, embedded as the axis of height in every `ℝ^q × ℝ`, with any smooth cut. -/
def line (q : ℕ) (a : ExtSimplex l → ℝ) (ha : ExtSimplex.IsSmooth a) :
    LongCut (Fin 1 → ℝ) (R 1) 1 q l where
  graph := euclideanGraph l (LinearEquiv.refl ℝ (Fin 1 → ℝ))
  isFamily := isStructuredFamily_euclidean _
  coordinate_eq_zero _ hz i _ := congrFun hz.1 i
  cut := a
  isSmooth_cut := ha
  transverse z hz _ := ⟨((z.1.1, (0, fun _ => 1)), pt fun _ => 1), ⟨hz.1, rfl, rfl⟩, rfl,
    one_ne_zero⟩

/-- A constant cut. -/
theorem isSmooth_const (c : ℝ) : ExtSimplex.IsSmooth fun _ : ExtSimplex l => c :=
  ⟨fun _ => c, contDiff_const, fun _ => rfl⟩

/-- The framed line is a long manifold, and every number is a cut of it. -/
theorem exists_line (q : ℕ) (c : ℝ) :
    ∃ A : LongCut (Fin 1 → ℝ) (R 1) 1 q 0, A.graph.Nonempty ∧ A.cut = fun _ => c :=
  ⟨line q _ (isSmooth_const c), ⟨(((0, 0, ExtSimplex.vertex 0), 0), pt 0), rfl, rfl, rfl⟩, rfl⟩

/-- Cuts move up, not down. -/
theorem line_le_line_iff (q : ℕ) (b c : ℝ) :
    line (l := l) q _ (isSmooth_const b) ≤ line q _ (isSmooth_const c) ↔ b ≤ c := by
  rw [le_iff]
  refine ⟨fun ⟨_, h⟩ => h.elim (fun h => (congrFun h (ExtSimplex.vertex 0)).le)
    fun h => (h (ExtSimplex.vertex 0)).le, fun h => ⟨rfl, ?_⟩⟩
  rcases h.eq_or_lt with rfl | h
  · exact .inl rfl
  · exact .inr fun _ => h

/-- A smooth cut that touches another from above at one parameter does not follow it. -/
theorem not_line_le_line_touching :
    ¬ line (l := 1) 0 _ (isSmooth_const 0) ≤
      line 0 (fun s => s.1 0 ^ 2) ⟨fun x => x 0 ^ 2, by fun_prop, fun _ => rfl⟩ := by
  rw [le_iff]
  rintro ⟨-, h | h⟩
  · have := congrFun h (ExtSimplex.vertex 0)
    simp [line, ExtSimplex.vertex] at this
  · have := h (ExtSimplex.vertex 1)
    simp [line, ExtSimplex.vertex] at this

/-- An edge of the diagonal leads from the first cut over the first vertex to the last cut over
the last vertex: one from the line with the cut `b` to the line with a higher cut `c`. -/
theorem exists_edge (q : ℕ) {b c : ℝ} (h : b ≤ c) :
    ∃ σ : (longCutSpace (Fin 1 → ℝ) (R 1) 1 q).obj (op ⦋1⦌),
      simplexEquiv 0 ((longCutSpace (Fin 1 → ℝ) (R 1) 1 q).δ 1 σ) 0 =
        line q _ (isSmooth_const b) ∧
      simplexEquiv 0 ((longCutSpace (Fin 1 → ℝ) (R 1) 1 q).δ 0 σ) 0 =
        line q _ (isSmooth_const c) := by
  refine ⟨(simplexEquiv 1).symm ⟨![line q _ (isSmooth_const b), line q _ (isSmooth_const c)],
    Fin.monotone_iff_le_succ.2 fun i => ?_⟩, ?_, ?_⟩
  · rw [Subsingleton.elim i 0]
    exact (line_le_line_iff q b c).2 h
  · exact LongCut.ext rfl rfl
  · exact LongCut.ext rfl rfl

/-- Two cuts of comparable families are equal or apart: the smaller one does not touch the larger
one from below. -/
theorem cut_eq_or_lt_of_le :
    ∀ A B : LongCut (Fin 1 → ℝ) (Bundle.Trivial PUnit (Fin 1 → ℝ)) 1 0 1, A ≤ B →
      A.cut = B.cut ∨ ∀ s, A.cut s < B.cut s :=
  fun A B h => ((le_iff A B).1 h).2

/-- The order of the simplicial partially ordered set is that of the cuts. -/
theorem cut_le_cut_of_le :
    ∀ A B : (longCutPosets (Fin 1 → ℝ) (Bundle.Trivial PUnit (Fin 1 → ℝ)) 1 0).obj (op ⦋0⦌),
      A ≤ B → LongCut.cut A ≤ LongCut.cut B :=
  fun _ _ h => h.2.1

/-- The cuts of a manifold of dimension `0` miss it. -/
theorem graphTime_ne_cut :
    ∀ A : LongCut (Fin 0 → ℝ) (Bundle.Trivial PUnit (Fin 0 → ℝ)) 0 0 0, ∀ z ∈ A.graph,
      graphTime z ≠ A.cut (graphParam z) := by
  intro A z hz h
  obtain ⟨-, M, f, hM, -, hG, hreg⟩ := exists_longCut_iff.1 ⟨A, rfl, rfl⟩
  rw [← hG] at hz
  obtain ⟨v, rfl⟩ := hz
  obtain ⟨w, hw, hne⟩ := (isCutAt_iff hM.submersion v.2.1).1 (hreg _ v.2.1 h)
  have h0 : Module.finrank ℝ (verticalSpace M v.1.1) = 0 := finrank_verticalSpace hM v.2.1
  have : Subsingleton (verticalSpace M v.1.1) := Module.finrank_zero_iff.1 h0
  have hw0 : w = 0 := congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : verticalSpace M v.1.1) 0)
  exact hne (by simp [hw0])

/-- Finitely many framed vertical lines in `ℝ^q × ℝ`, with a constant cut. -/
def lines (l : ℕ) {q : ℕ} (S : Finset (Fin q → ℝ)) (c : ℝ) :
    LongCut (Fin 1 → ℝ) (R 1) 1 q l where
  graph := pointsGraph l S
  isFamily := isStructuredFamily_points S
  coordinate_eq_zero := by
    rintro z ⟨⟨p, -, hp⟩, -⟩ i hi
    rw [hp]
    exact dif_neg (Nat.not_lt.2 (Nat.cast_le.1 hi))
  cut _ := c
  isSmooth_cut := isSmooth_const c
  transverse z hz _ := ⟨((z.1.1, (0, fun _ => 1)), pt fun _ => 1), ⟨hz.1, rfl, rfl⟩, rfl,
    one_ne_zero⟩

/-- Long manifolds may leave the axis: in `ℝ^1 × ℝ` one has a point with a non-zero coordinate in
the background space. -/
theorem exists_coordinate_ne_zero :
    ∃ A : LongCut (Fin 1 → ℝ) (Bundle.Trivial PUnit (Fin 1 → ℝ)) 1 1 0,
      ∃ z ∈ A.graph, z.1.1.1 0 ≠ 0 :=
  ⟨lines 0 {fun _ => 1} 0,
    (((extendZero 1 (fun _ => 1), 0, ExtSimplex.vertex 0), (0, 0)), pt 0),
    ⟨⟨_, Finset.mem_singleton_self _, rfl⟩, rfl, rfl⟩, by simp [extendZero]⟩

/-- In `ℝ^∞ × ℝ` no coordinate vanishes on all long manifolds. -/
theorem exists_top_coordinate_ne_zero :
    ∀ n : ℕ, ∃ A : LongCut (Fin 1 → ℝ) (Bundle.Trivial PUnit (Fin 1 → ℝ)) 1 ⊤ 0,
      ∃ z ∈ A.graph, z.1.1.1 n ≠ 0 := fun n => by
  obtain ⟨A, hA, -⟩ := exists_longCut_top_iff.2 ⟨n + 1, lines 0 {fun _ => 1} 0, rfl, rfl⟩
  exact ⟨A, (((extendZero (n + 1) (fun _ => 1), 0, ExtSimplex.vertex 0), (0, 0)), pt 0),
    hA ▸ ⟨⟨_, Finset.mem_singleton_self _, rfl⟩, rfl, rfl⟩, by simp [extendZero]⟩

/-- The background space is `ℝ^q`: in `ℝ^(q+1) × ℝ` there is a long manifold that does not lie in
`ℝ^q × ℝ`. -/
theorem exists_graph_ne (q : ℕ) : ∃ A : LongCut (Fin 1 → ℝ) (R 1) 1 (q + 1) 0,
    ∀ B : LongCut (Fin 1 → ℝ) (R 1) 1 q 0, B.graph ≠ A.graph := by
  refine ⟨lines 0 {Pi.single (Fin.last q) 1} 0, fun B hB => ?_⟩
  have h := B.coordinate_eq_zero
    (((extendZero (q + 1) (Pi.single (Fin.last q) 1), 0, ExtSimplex.vertex 0), (0, 0)), pt 0)
    (hB ▸ ⟨⟨_, Finset.mem_singleton_self _, rfl⟩, rfl, rfl⟩) q le_rfl
  have : (⟨q, q.lt_succ_self⟩ : Fin (q + 1)) = Fin.last q := rfl
  simp [extendZero, this] at h

/-- The parabola `t = u^2` of the plane, constant in the parameter. -/
theorem levelSet_turning : levelSet turning = ({x | x.2.1 0 = x.1 0 ^ 2} : Set (Total 1 1 1)) := by
  ext x
  exact sub_eq_zero

/-- The tangent vectors of the parabola. -/
theorem mem_verticalSpace_turning {x : Total 1 1 1} (hx : x ∈ levelSet turning)
    (v : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    v ∈ verticalSpace (levelSet turning) x ↔ v.2 0 = 2 * x.1 0 * v.1 0 := by
  have hF : IsLocalEquation (Total.toAmbient '' levelSet turning) x.toAmbient
      (levelEquation turning) := isLocalEquation_levelSet contDiff_turning _
    ⟨(0, (fun _ => 1), 0), by simp, by rw [fderiv_turning]; simp [coordU, coordT]⟩
  change _ ∈ tangentSpace _ _ ↔ _
  rw [tangentSpace_eq_ker hF ⟨x, hx, rfl⟩, LinearMap.mem_ker]
  change fderiv ℝ (levelEquation turning) x.toAmbient ((v.1, v.2, 0) : Ambient 1 1 1) = 0 ↔ _
  rw [fderiv_levelEquation contDiff_turning, fderiv_turning]
  constructor
  · intro h
    have := congrFun h 1
    simp [coordU, coordT, Total.toAmbient] at this
    linarith
  · intro h
    funext i
    fin_cases i <;> simp [coordU, coordT, Total.toAmbient, h]

/-- The framing of the parabola by projection to the background line. -/
def parabolaFrame (q : verticalBundle (levelSet turning)) : TotalSpace (Fin 1 → ℝ) (R 1) :=
  pt q.1.2.1

/-- It is a bundle map. -/
theorem isBundleMap_parabolaFrame :
    IsBundleMap (Fin 1 → ℝ) (levelSet turning) parabolaFrame := by
  refine ⟨(Bundle.Trivial.homeomorphProd PUnit (Fin 1 → ℝ)).symm.continuous.comp
    (continuous_const.prodMk (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))),
    fun x => ?_⟩
  let U : verticalSpace (levelSet turning) x.1 ≃ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun v => v.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨(w, fun _ => 2 * x.1.1 0 * w 0),
        (mem_verticalSpace_turning x.2 _).2 rfl⟩
      left_inv := fun v => Subtype.ext (Prod.ext rfl (funext fun i => Subsingleton.elim 0 i ▸
        ((mem_verticalSpace_turning x.2 _).1 v.2).symm))
      right_inv := fun _ => rfl }
  exact ⟨PUnit.unit, U, fun v => rfl⟩

/-- The cuts of the parabola `t = u^2` are the smooth functions without zeros: at height `0` the
parabola is tangent to the horizontal, below it is empty. -/
theorem exists_parabola_iff (a : ExtSimplex 1 → ℝ) :
    (∃ A : LongCut (Fin 1 → ℝ) (R 1) 1 1 1, A.graph = bundleGraph parabolaFrame ∧ A.cut = a) ↔
      ExtSimplex.IsSmooth a ∧ ∀ s, a s ≠ 0 := by
  have hM : IsFamily 1 Set.univ (levelSet turning) := levelSet_turning ▸ isFamily_turning
  constructor
  · rintro ⟨A, hG, rfl⟩
    refine ⟨A.isSmooth_cut, fun s hs => ?_⟩
    have hx : ((0, 0, s) : Total 1 1 1) ∈ levelSet turning := by simp [levelSet_turning]
    let q₀ : verticalBundle (levelSet turning) := ⟨((0, 0, s), 0), hx, Submodule.zero_mem _⟩
    obtain ⟨w, hw, hwz, hne⟩ := A.transverse
      ((q₀.1.1.toInf, (extendZero 1 q₀.1.2.1, q₀.1.2.2)), parabolaFrame q₀) (hG ▸ ⟨q₀, rfl⟩) hs.symm
    rw [hG] at hw
    obtain ⟨q, rfl⟩ := hw
    have hq : q.1.1 = (0, 0, s) := Total.toInf_injective hwz
    apply hne
    have := (mem_verticalSpace_turning q.2.1 _).1 q.2.2
    rw [hq] at this
    simpa using this
  · rintro ⟨ha, hne⟩
    refine exists_longCut_iff.2 ⟨ha, _, _, hM, isBundleMap_parabolaFrame, rfl, fun x hx hxa => ?_⟩
    refine (isCutAt_iff hM.submersion hx).2 ⟨(fun _ => 1, fun _ => 2 * x.1 0),
      (mem_verticalSpace_turning hx _).2 (by simp), ?_⟩
    have h1 : x.2.1 0 = x.1 0 ^ 2 := by simpa [levelSet_turning] using hx
    have h2 : x.1 0 ≠ 0 := fun h => hne x.2.2 (by rw [← hxa, h1, h]; simp)
    simpa using h2

/-- The manifolds move: an edge of the diagonal may join different long manifolds, here the line
and the parabola `u = t^2`. -/
theorem exists_edge_graph_ne :
    ∃ σ : (longCutSpace (Fin 1 → ℝ) (Bundle.Trivial PUnit (Fin 1 → ℝ)) 1 1).obj (op ⦋1⦌),
      (nerveEquiv (C := LongCut (Fin 1 → ℝ) (Bundle.Trivial PUnit (Fin 1 → ℝ)) 1 1 0)
        ((longCutSpace (Fin 1 → ℝ) (Bundle.Trivial PUnit (Fin 1 → ℝ)) 1 1).δ 0 σ)).graph ≠
      (nerveEquiv (C := LongCut (Fin 1 → ℝ) (Bundle.Trivial PUnit (Fin 1 → ℝ)) 1 1 0)
        ((longCutSpace (Fin 1 → ℝ) (Bundle.Trivial PUnit (Fin 1 → ℝ)) 1 1).δ 1 σ)).graph := by
  obtain ⟨f, hf, -⟩ := exists_isStructuredFamily_parabola
  obtain ⟨A, hA, -⟩ := exists_longCut_iff.2 ⟨isSmooth_const 0, _, f, isFamily_parabola, hf, rfl,
    fun x hx _ => (isCutAt_iff isFamily_parabola.submersion hx).2
      ⟨(fun _ => 2 * x.2.2.1 1 * x.2.1 0, fun _ => 1),
        (mem_verticalSpace_parabola hx _).2 (by simp), one_ne_zero⟩⟩
  refine ⟨(simplexEquiv 1).symm ⟨fun _ => A, monotone_const⟩, fun h => ?_⟩
  have hd : ∀ i j : Fin 2, j = i.succAbove 0 →
      ExtSimplex.map (SimplexCategory.δ (n := 0) i).toOrderHom (ExtSimplex.vertex 0) =
        ExtSimplex.vertex j := fun i j h => h ▸ ExtSimplex.map_vertex _ _
  have hx : ((fun _ => 1, fun _ => 1, ExtSimplex.vertex 1) : Total 1 1 1) ∈ levelSet parabola := by
    simp [levelSet, parabola, coordU, coordS, coordT, Total.toAmbient, ExtSimplex.vertex]
  let v : verticalBundle (levelSet parabola) := ⟨(_, 0), hx, Submodule.zero_mem _⟩
  let z : GraphInf (Fin 1 → ℝ) (R 1) 1 0 :=
    (((extendZero 1 fun _ => 1, fun _ => 1, ExtSimplex.vertex 0), (extendZero 1 0, 0)), f v)
  have hz : GraphInf.map (SimplexCategory.δ (n := 0) 0).toOrderHom z ∈ A.graph := by
    rw [hA]
    exact ⟨v, Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (hd 0 1 rfl).symm)) rfl) rfl⟩
  have hz' : GraphInf.map (SimplexCategory.δ (n := 0) 1).toOrderHom z ∈ A.graph :=
    (Set.ext_iff.1 h z).1 hz
  rw [hA] at hz'
  obtain ⟨w, hw⟩ := hz'
  have hw' : w.1.1.toInf = TotalInf.map (SimplexCategory.δ (n := 0) 1).toOrderHom z.1.1 :=
    congrArg (fun y => y.1.1) hw
  have h1 : w.1.1 = ((fun _ => 1, fun _ => 1, ExtSimplex.vertex 0) : Total 1 1 1) :=
    Total.toInf_injective (hw'.trans (Prod.ext rfl (Prod.ext rfl (hd 1 0 rfl))))
  have h2 := w.2.1
  rw [h1] at h2
  simp [levelSet, parabola, coordU, coordS, coordT, Total.toAmbient, ExtSimplex.vertex] at h2

end

end Published.CobordismCategory.LongCutsSanity
