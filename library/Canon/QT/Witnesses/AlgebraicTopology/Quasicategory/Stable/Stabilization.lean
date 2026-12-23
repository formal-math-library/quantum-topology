import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization.Sanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory

namespace QT.Witnesses.AlgebraicTopology.Quasicategory.Stable.Stabilization

open SSet

/-- The vertex `i` of an `n`-simplex. -/
def vtx {K : SSet.{u}} {n : ℕ} (i : Fin (n + 1)) (σ : K _⦋n⦌) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ

/-- The value in `Fin 2` of a vertex of `Δ[1]`. -/
abbrev val (v : (Δ[1] : SSet.{u}) _⦋0⦌) : Fin 2 := stdSimplex.obj₀Equiv v

/-- The vertex `i` of `Δ[1]`. -/
abbrev pt (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- The vertex of the `n`-simplex `s` of `Δ[1]` at `i` has value `s i`. -/
theorem val_vtx {n : ℕ} (s : (Δ[1] : SSet.{u}) _⦋n⦌) (i : Fin (n + 1)) :
    val (vtx i s) = s i := rfl

/-- The values of the vertices of a simplex of `Δ[1]` increase. -/
theorem val_vtx_mono {n : ℕ} (s : (Δ[1] : SSet.{u}) _⦋n⦌) {i j : Fin (n + 1)} (h : i ≤ j) :
    val (vtx i s) ≤ val (vtx j s) :=
  stdSimplex.monotone_apply s h

/-- A map to `Δ[1]` from a function on vertices increasing along every simplex. -/
def toInterval (K : SSet.{u}) (f : K _⦋0⦌ → Fin 2)
    (hf : ∀ (n : ℕ) (σ : K _⦋n⦌) (i j : Fin (n + 1)), i ≤ j → f (vtx i σ) ≤ f (vtx j σ)) :
    K ⟶ Δ[1] where
  app m := TypeCat.ofHom fun σ => stdSimplex.objMk
    ⟨fun i => f (vtx (K := K) (n := m.unop.len) i σ), fun _ _ h => hf _ σ _ _ h⟩
  naturality m m' θ := by
    ext σ
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    ext i
    change ((f (K.map (SimplexCategory.const ⦋0⦌ _ i).op (K.map θ σ)) : ℕ)) =
      (f (K.map (SimplexCategory.const ⦋0⦌ _ (θ.unop.toOrderHom i)).op σ) : ℕ)
    rw [← Functor.map_comp_apply, show θ ≫ (SimplexCategory.const ⦋0⦌ _ i).op =
      (SimplexCategory.const ⦋0⦌ _ i ≫ θ.unop).op from rfl, SimplexCategory.const_comp]

/-- The vertex `0` of a vertex is itself. -/
theorem vtx_zero {K : SSet.{u}} (v : K _⦋0⦌) : vtx 0 v = v := by
  rw [vtx, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))]
  simp

/-- A constant map at a vertex, on vertices. -/
theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y :=
  vtx_zero y

/-- `toInterval` on vertices. -/
theorem toInterval_app (K : SSet.{u}) (f : K _⦋0⦌ → Fin 2) (hf) (v : K _⦋0⦌) :
    (toInterval K f hf).app _ v = pt (f v) := by
  apply stdSimplex.obj₀Equiv.injective
  change f (vtx 0 v) = stdSimplex.obj₀Equiv.{u} (stdSimplex.obj₀Equiv.symm (f v))
  rw [vtx_zero, Equiv.apply_symm_apply]

/-- Maps into `Y` are determined by their values on vertices. -/
def VertexDetermined (Y : SSet.{u}) : Prop :=
  ∀ ⦃W : SSet.{u}⦄ (f g : W ⟶ Y), (∀ w : W _⦋0⦌, f.app _ w = g.app _ w) → f = g

/-- Maps into `Δ[1]` are determined on vertices. -/
theorem vertexDetermined_interval : VertexDetermined (Δ[1] : SSet.{u}) := by
  intro W f g h
  ext d y
  induction d using Opposite.rec with | op d => ?_
  apply SSet.stdSimplex.ext
  intro k
  have := congrArg (fun s : (Δ[1] : SSet.{u}) _⦋0⦌ => s 0)
    (h (W.map (SimplexCategory.const ⦋0⦌ d k).op y))
  simp only [NatTrans.naturality_apply] at this
  exact this

/-- Evaluation `K × Y^K ⟶ Y` on simplices. -/
def evv {K Y : SSet.{u}} {n : ℕ} (k : K _⦋n⦌) (F : ((ihom K).obj Y) _⦋n⦌) : Y _⦋n⦌ :=
  ((ihom.ev K).app Y).app _ (k, F)

/-- `uncurry` on simplices. -/
theorem uncurry_app {K Y W : SSet.{u}} (f : W ⟶ (ihom K).obj Y) {n : ℕ} (k : K _⦋n⦌)
    (w : W _⦋n⦌) : (uncurry f).app _ (k, w) = evv k (f.app _ w) := rfl

/-- `curry` on simplices. -/
theorem evv_curry {K Y W : SSet.{u}} (h : K ⊗ W ⟶ Y) {n : ℕ} (k : K _⦋n⦌) (w : W _⦋n⦌) :
    evv k ((curry h).app _ w) = h.app _ (k, w) := by
  rw [← uncurry_app, uncurry_curry]

/-- Evaluation is natural in the target. -/
theorem evv_map {K Y Y' : SSet.{u}} (g : Y ⟶ Y') {n : ℕ} (k : K _⦋n⦌)
    (F : ((ihom K).obj Y) _⦋n⦌) : evv k (((ihom K).map g).app _ F) = g.app _ (evv k F) :=
  congrArg (fun φ : K ⊗ (ihom K).obj Y ⟶ Y' => φ.app _ (k, F)) (ihom.ev_naturality K g)

/-- Evaluation commutes with taking vertices. -/
theorem vtx_evv {K Y : SSet.{u}} {n : ℕ} (i : Fin (n + 1)) (k : K _⦋n⦌)
    (F : ((ihom K).obj Y) _⦋n⦌) : vtx i (evv k F) = evv (vtx i k) (vtx i F) := by
  have h := NatTrans.naturality_apply ((ihom.ev K).app Y) (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
  exact (h (k, F)).symm

/-- Exponentials of a vertex-determined simplicial set are vertex-determined. -/
theorem vertexDetermined_ihom {K Y : SSet.{u}} (hY : VertexDetermined Y) :
    VertexDetermined ((ihom K).obj Y) := by
  intro W f g h
  apply uncurry_injective
  apply hY
  rintro ⟨k, w⟩
  rw [uncurry_app, uncurry_app, h]

/-- Vertices of an exponential of a vertex-determined simplicial set are determined by
their values. -/
theorem ihom_vertex_ext {K Y : SSet.{u}} (hY : VertexDetermined Y)
    {F G : ((ihom K).obj Y) _⦋0⦌} (h : ∀ k, evv k F = evv k G) : F = G := by
  apply yonedaEquiv.symm.injective
  apply uncurry_injective
  apply hY
  rintro ⟨k, z⟩
  rw [uncurry_app, uncurry_app, yonedaEquiv_symm_zero, yonedaEquiv_symm_zero, const_app_zero,
    const_app_zero, h]

/-- Vertices of a pullback are determined by their projections. -/
theorem pullback_vertex_ext {A B Z : SSet.{u}} {f : A ⟶ Z} {g : B ⟶ Z}
    {c c' : (pullback f g) _⦋0⦌} (h₁ : (pullback.fst f g).app _ c = (pullback.fst f g).app _ c')
    (h₂ : (pullback.snd f g).app _ c = (pullback.snd f g).app _ c') : c = c' := by
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext <;> apply yonedaEquiv.injective <;>
    simp only [yonedaEquiv_comp, Equiv.apply_symm_apply, h₁, h₂]

/-- Pullbacks of vertex-determined simplicial sets are vertex-determined. -/
theorem vertexDetermined_pullback {A B Z : SSet.{u}} {f : A ⟶ Z} {g : B ⟶ Z}
    (hA : VertexDetermined A) (hB : VertexDetermined B) : VertexDetermined (pullback f g) := by
  intro W x y h
  apply pullback.hom_ext
  · exact hA _ _ fun w => congrArg ((pullback.fst f g).app _) (h w)
  · exact hB _ _ fun w => congrArg ((pullback.snd f g).app _) (h w)

/-- Products of vertex-determined simplicial sets are vertex-determined. -/
theorem vertexDetermined_tensor {A B : SSet.{u}} (hA : VertexDetermined A)
    (hB : VertexDetermined B) : VertexDetermined (A ⊗ B) := by
  intro W x y h
  apply CartesianMonoidalCategory.hom_ext
  · exact hA _ _ fun w => congrArg ((fst A B).app _) (h w)
  · exact hB _ _ fun w => congrArg ((snd A B).app _) (h w)

/-- Evaluating a family of edges at a vertex of `Δ¹`. -/
theorem comp_eval {W X : SSet.{u}} (g : W ⟶ (ihom Δ[1]).obj X) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    g ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X = lift (const v) (𝟙 W) ≫ uncurry g := by
  rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The vertices `(pt j, w)` of `Δ[1] × W`. -/
theorem vertex_prod_eq {W : SSet.{u}} (j : Fin 2) (w : W _⦋0⦌) :
    ((pt j, w) : ((Δ[1] : SSet.{u}) ⊗ W) _⦋0⦌) = (lift (const (pt j)) (𝟙 W)).app _ w :=
  Prod.ext (const_app_zero _ _).symm rfl

/-- In a vertex-determined simplicial set, two maps into a mapping space agree. -/
theorem homSpace_hom_ext {Q : SSet.{u}} (hQ : VertexDetermined Q) {a b : Q _⦋0⦌}
    {W : SSet.{u}} (x y : W ⟶ homSpace Q a b) : x = y := by
  have key (z : W ⟶ homSpace Q a b) :
      lift (const (pt 0)) (𝟙 W) ≫ uncurry (z ≫ pullback.fst _ _) = const a ∧
        lift (const (pt 1)) (𝟙 W) ≫ uncurry (z ≫ pullback.fst _ _) = const b := by
    rw [← comp_eval, ← comp_eval]
    exact ⟨z ≫= pullback.condition_assoc (fst _ _), z ≫= pullback.condition_assoc (snd _ _)⟩
  apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply uncurry_injective
  apply hQ
  rintro ⟨e, w⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
  rw [vertex_prod_eq]
  fin_cases i
  · exact congrArg (fun f => f.app _ w) ((key x).1.trans (key y).1.symm)
  · exact congrArg (fun f => f.app _ w) ((key x).2.trans (key y).2.symm)

/-- An edge `m` from `a` to `b` as a family of vertices of the mapping space. -/
noncomputable def homSpaceLift (W : SSet.{u}) {Q : SSet.{u}} {a b : Q _⦋0⦌}
    (m : (Δ[1] : SSet.{u}) ⟶ Q) (h0 : m.app _ (pt 0) = a) (h1 : m.app _ (pt 1) = b) :
    W ⟶ homSpace Q a b :=
  pullback.lift (curry (fst _ _ ≫ m)) (stdSimplex.isTerminalObj₀.from W) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, lift_fst, comp_const, comp_eval, uncurry_curry,
        lift_fst_assoc, const_comp, h0]
    · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, comp_const, comp_eval, uncurry_curry,
        lift_fst_assoc, const_comp, h1])

/-- In a vertex-determined simplicial set, a vertex with an edge to every vertex is
initial (every mapping space out of it is a point). -/
theorem isHomInitial_of_edges {Q : SSet.{u}} (hQ : VertexDetermined Q) {a : Q _⦋0⦌}
    (h : ∀ b, ∃ m : (Δ[1] : SSet.{u}) ⟶ Q, m.app _ (pt 0) = a ∧ m.app _ (pt 1) = b) :
    IsHomInitial Q a := by
  intro b
  obtain ⟨m, h0, h1⟩ := h b
  exact StabilizationSanity.trivialFibrations_toUnit_of_isTerminal (IsTerminal.ofUniqueHom
    (fun W => homSpaceLift W m h0 h1) (fun _ _ => homSpace_hom_ext hQ _ _))

/-- The degenerate `n`-simplex at a vertex. -/
def deg {K : SSet.{u}} (n : ℕ) (v : K _⦋0⦌) : K _⦋n⦌ :=
  K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v

/-- The vertices of a degenerate simplex. -/
theorem vtx_deg {K : SSet.{u}} {n : ℕ} (i : Fin (n + 1)) (v : K _⦋0⦌) : vtx i (deg n v) = v := by
  rw [vtx, deg, ← Functor.map_comp_apply, ← op_comp]
  exact vtx_zero v

/-- Evaluation along a simplex is increasing. -/
theorem val_evv_mono {K : SSet.{u}} {n : ℕ} (k : K _⦋n⦌)
    (σ : ((ihom K).obj (Δ[1] : SSet.{u})) _⦋n⦌) {i j : Fin (n + 1)} (h : i ≤ j) :
    val (evv (vtx i k) (vtx i σ)) ≤ val (evv (vtx j k) (vtx j σ)) := by
  rw [← vtx_evv, ← vtx_evv]
  exact val_vtx_mono _ h

/-- In `Fin 2`, an element above `1` is `1`. -/
theorem eq_one_of_le {x : Fin 2} (h : 1 ≤ x) : x = 1 := by
  revert x h
  decide

/-- The functor quasi-category `Fun(N(ℤ≥0), Δ[1])` of sequences in `{0 < 1}`. -/
abbrev Seq : SSet.{u} := (ihom seqIndex.{u}).obj Δ[1]

/-- The supremum of a sequence in `{0 < 1}`. -/
noncomputable def sup (F : Seq.{u} _⦋0⦌) : Fin 2 := by
  classical exact if ∃ k : seqIndex.{u} _⦋0⦌, val (evv k F) = 1 then 1 else 0

/-- Each term lies below the supremum. -/
theorem le_sup (F : Seq.{u} _⦋0⦌) (k : seqIndex.{u} _⦋0⦌) : val (evv k F) ≤ sup F := by
  unfold sup
  split_ifs with h
  · revert k; intro k; generalize val (evv k F) = x; revert x; decide
  · have : val (evv k F) ≠ 1 := fun h' => h ⟨k, h'⟩
    revert this; generalize val (evv k F) = x; revert x; decide

/-- The supremum is least. -/
theorem sup_le (F : Seq.{u} _⦋0⦌) (x : Fin 2) (h : ∀ k, val (evv k F) ≤ x) : sup F ≤ x := by
  unfold sup
  split_ifs with h'
  · obtain ⟨k, hk⟩ := h'
    have := h k
    rw [hk] at this
    exact this
  · exact Fin.zero_le x

/-- The supremum increases along simplices. -/
theorem sup_mono {n : ℕ} (σ : Seq.{u} _⦋n⦌) {i j : Fin (n + 1)} (h : i ≤ j) :
    sup (vtx i σ) ≤ sup (vtx j σ) :=
  sup_le _ _ fun k => by
    have := val_evv_mono (deg n k) σ h
    rw [vtx_deg, vtx_deg] at this
    exact this.trans (le_sup _ k)

/-- Evaluation at a vertex of `Δ¹`, read through `X^{Δ⁰}`. -/
theorem evv_evVertex {B : SSet.{u}} (i : Fin 2) {n : ℕ} (z : (Δ[0] : SSet.{u}) _⦋n⦌)
    (E : (sHom Δ[1] B) _⦋n⦌) :
    evv (K := Δ[0]) z ((B.evVertex i).app _ E) = evv (K := Δ[1]) ((const (pt i)).app _ z) E :=
  rfl

/-- `X ≅ X^{Δ⁰}` on simplices. -/
theorem evv_toEHom {B : SSet.{u}} {n : ℕ} (z : (Δ[0] : SSet.{u}) _⦋n⦌) (b : B _⦋n⦌) :
    evv (K := Δ[0]) z ((B.toEHomStdSimplexZero).app _ b) = b := by
  change B.map (𝟙 _) b = b
  simp

/-- `pt` inverts `val`. -/
theorem pt_val (v : (Δ[1] : SSet.{u}) _⦋0⦌) : pt (val v) = v :=
  Equiv.symm_apply_apply _ _

/-- `val` inverts `pt`. -/
theorem val_pt (i : Fin 2) : val (pt.{u} i) = i :=
  Equiv.apply_symm_apply _ _

/-- The colimit functor `Fun(N(ℤ≥0), Δ[1]) ⟶ Δ[1]`: a sequence goes to its supremum. -/
noncomputable def colim : Seq.{u} ⟶ Δ[1] :=
  toInterval _ sup fun _ σ _ _ h => sup_mono σ h

/-- The value of the colimit functor. -/
theorem colim_app (F : Seq.{u} _⦋0⦌) : colim.app _ F = pt (sup F) :=
  toInterval_app _ _ _ _

/-- The values of the colimit cocone: `F k` at `0`, the supremum at `1`. -/
noncomputable def legVal (x : ((Δ[1] : SSet.{u}) ⊗ (seqIndex.{u} ⊗ Seq.{u})) _⦋0⦌) : Fin 2 :=
  if val x.1 = 0 then val (evv x.2.1 x.2.2) else sup x.2.2

/-- The values of the colimit cocone increase along simplices. -/
theorem legVal_mono {n : ℕ} (x : ((Δ[1] : SSet.{u}) ⊗ (seqIndex.{u} ⊗ Seq.{u})) _⦋n⦌)
    {i j : Fin (n + 1)} (h : i ≤ j) : legVal (vtx i x) ≤ legVal (vtx j x) := by
  obtain ⟨τ, κ, σ⟩ := x
  have hτ := val_vtx_mono τ h
  change (if val (vtx i τ) = 0 then val (evv (vtx i κ) (vtx i σ)) else sup (vtx i σ)) ≤
    (if val (vtx j τ) = 0 then val (evv (vtx j κ) (vtx j σ)) else sup (vtx j σ))
  split_ifs with h1 h2 h2
  · exact val_evv_mono κ σ h
  · exact (le_sup _ _).trans (sup_mono σ h)
  · rw [h2] at hτ
    exact absurd (Fin.le_zero_iff.mp hτ) h1
  · exact sup_mono σ h

/-- The colimit cocone, uncurried. -/
noncomputable def legs : (Δ[1] : SSet.{u}) ⊗ (seqIndex.{u} ⊗ Seq.{u}) ⟶ Δ[1] :=
  toInterval _ legVal fun _ x _ _ h => legVal_mono x h

/-- The natural colimit cocone `Fun(N(ℤ≥0), Δ[1]) ⟶ Fun(N(ℤ≥0), Δ[1]^{Δ¹})`: the leg at `k` is
the edge `F k ⟶ sup F`. -/
noncomputable def cocone :
    Seq.{u} ⟶ (ihom seqIndex.{u}).obj (sHom Δ[1] (Δ[1] : SSet.{u})) :=
  curry (curry legs)

/-- The values of the colimit cocone. -/
theorem evv_cocone (F : Seq.{u} _⦋0⦌) (k : seqIndex.{u} _⦋0⦌) (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    evv t (evv k (cocone.app _ F)) = pt (if val t = 0 then val (evv k F) else sup F) :=
  ((congrArg (evv t) (evv_curry (curry legs) k F)).trans (evv_curry legs t (k, F))).trans
    (toInterval_app _ _ _ _)

/-- The leg of the colimit cocone at a vertex of `Δ¹`, read through `X^{Δ⁰}`. -/
theorem evv_evVertex_cocone (i : Fin 2) (F : Seq.{u} _⦋0⦌) (k : seqIndex.{u} _⦋0⦌)
    (z : (Δ[0] : SSet.{u}) _⦋0⦌) :
    evv z (evv k (((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex i)).app _
      (cocone.app _ F))) = pt (if i = 0 then val (evv k F) else sup F) :=
  calc _ = evv z (((Δ[1] : SSet.{u}).evVertex i).app _ (evv k (cocone.app _ F))) :=
        congrArg (evv z) (evv_map _ k _)
    _ = evv (pt i) (evv k (cocone.app _ F)) :=
        (evv_evVertex i z _).trans (congrArg (fun v => evv v _) (const_app_zero _ z))
    _ = _ := by rw [evv_cocone, val_pt]

/-- `Fun(N(ℤ≥0), Δ[1]^{Δ⁰})` is vertex-determined. -/
theorem vertexDetermined_seq₀ :
    VertexDetermined ((ihom seqIndex.{u}).obj (sHom Δ[0] (Δ[1] : SSet.{u}))) :=
  vertexDetermined_ihom (vertexDetermined_ihom vertexDetermined_interval)

/-- Vertices of `Fun(N(ℤ≥0), Δ[1]^{Δ^m})` are determined by their values. -/
theorem seq_vertex_ext {m : ℕ} {F G : ((ihom seqIndex.{u}).obj (sHom Δ[m] (Δ[1] : SSet.{u}))) _⦋0⦌}
    (h : ∀ k t, evv t (evv k F) = evv t (evv k G)) : F = G :=
  ihom_vertex_ext (vertexDetermined_ihom vertexDetermined_interval) fun k =>
    ihom_vertex_ext vertexDetermined_interval (h k)

theorem cocone_src : cocone.{u} ≫ (ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 0) =
    (ihom seqIndex.{u}).map (Δ[1] : SSet.{u}).toEHomStdSimplexZero := by
  refine vertexDetermined_seq₀ _ _ fun F => seq_vertex_ext fun k z => ?_
  exact ((evv_evVertex_cocone 0 F k z).trans (by rw [if_pos rfl, pt_val])).trans
    ((evv_toEHom z _).symm.trans (congrArg (evv z) (evv_map _ k F).symm))

theorem cocone_tgt : cocone.{u} ≫ (ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 1) =
    colim ≫ curry (snd seqIndex.{u} Δ[1] ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero) := by
  refine vertexDetermined_seq₀ _ _ fun F => seq_vertex_ext fun k z => ?_
  calc _ = pt (sup F) :=
        (evv_evVertex_cocone 1 F k z).trans (congrArg pt (if_neg (by decide)))
    _ = colim.app _ F := (colim_app F).symm
    _ = evv z ((Δ[1] : SSet.{u}).toEHomStdSimplexZero.app _ (colim.app _ F)) :=
        (evv_toEHom z _).symm
    _ = _ := congrArg (evv z)
        (evv_curry (snd seqIndex.{u} Δ[1] ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero) k
          (colim.app _ F)).symm

section Cocones

variable (p : seqIndex.{u} ⟶ (Δ[1] : SSet.{u}))

/-- The cocone quasi-category of `p` is vertex-determined. -/
theorem vertexDetermined_cocone : VertexDetermined (coconeSpace p) :=
  vertexDetermined_pullback
    (vertexDetermined_ihom (vertexDetermined_ihom vertexDetermined_interval))
    vertexDetermined_interval

/-- `Fun(N(ℤ≥0), Δ[1]^{Δ⁰})`. -/
abbrev Seq₀ : SSet.{u} := (ihom seqIndex.{u}).obj (sHom Δ[0] (Δ[1] : SSet.{u}))

/-- The vertex of `Δ[0]`. -/
abbrev pt₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- Evaluation at a vertex of `Δ¹` of a family of edges, read through `X^{Δ⁰}`. -/
theorem evv_map_evVertex (i : Fin 2)
    (L : ((ihom seqIndex.{u}).obj (sHom Δ[1] (Δ[1] : SSet.{u}))) _⦋0⦌) (k : seqIndex.{u} _⦋0⦌) :
    evv pt₀ (evv k (((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex i)).app _ L)) =
      evv (pt i) (evv k L) :=
  (congrArg (evv pt₀) (evv_map _ k _)).trans
    ((evv_evVertex i pt₀ _).trans (congrArg (fun v => evv v _) (const_app_zero _ _)))

/-- The diagram `p` as a vertex of `Fun(N(ℤ≥0), Δ[1])`, evaluated. -/
theorem evv_diagramVertex (k : seqIndex.{u} _⦋0⦌) : evv k (diagramVertex p) = p.app _ k :=
  evv_curry (fst seqIndex.{u} Δ[0] ≫ p) k _

/-- The diagram `p`, read through `X^{Δ⁰}`, evaluated. -/
theorem evv_diagramVertex_toEHom (k : seqIndex.{u} _⦋0⦌) :
    evv pt₀ (evv k (diagramVertex (p ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero))) = p.app _ k :=
  (congrArg (evv pt₀) (evv_curry (fst seqIndex.{u} Δ[0] ≫ p ≫ _) k _)).trans (evv_toEHom _ _)

/-- The legs of a cocone start at the diagram. -/
theorem coconeLegs_zero (d : (coconeSpace p) _⦋0⦌) (k : seqIndex.{u} _⦋0⦌) :
    evv (pt 0) (evv k (coconeLegs d)) = p.app _ k := by
  have h : ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 0)).app _ (coconeLegs d) =
      (const (diagramVertex (p ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero))).app _
        (coconeApex d) :=
    congrArg ((fst Seq₀.{u} Seq₀.{u} : Seq₀ ⊗ Seq₀ ⟶ Seq₀).app _)
      (congrArg (fun φ => φ.app _ d) (pullback.condition (f :=
      lift ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 0))
        ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 1)))))
  rw [const_app_zero] at h
  exact (evv_map_evVertex 0 _ k).symm.trans ((congrArg (fun L => evv pt₀ (evv k L)) h).trans
    (evv_diagramVertex_toEHom p k))

/-- The legs of a cocone end at the apex. -/
theorem coconeLegs_one (d : (coconeSpace p) _⦋0⦌) (k : seqIndex.{u} _⦋0⦌) :
    evv (pt 1) (evv k (coconeLegs d)) = coconeApex d := by
  have h : ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 1)).app _ (coconeLegs d) =
      (curry (snd seqIndex.{u} Δ[1] ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero)).app _
        (coconeApex d) :=
    congrArg ((snd Seq₀.{u} Seq₀.{u} : Seq₀ ⊗ Seq₀ ⟶ Seq₀).app _)
      (congrArg (fun φ => φ.app _ d) (pullback.condition (f :=
      lift ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 0))
        ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 1)))))
  exact (evv_map_evVertex 1 _ k).symm.trans ((congrArg (fun L => evv pt₀ (evv k L)) h).trans
    ((congrArg (evv pt₀) (evv_curry _ k _)).trans (evv_toEHom _ _)))

/-- Vertices of an image simplex. -/
theorem vtx_app {K L : SSet.{u}} (f : K ⟶ L) {n : ℕ} (i : Fin (n + 1)) (σ : K _⦋n⦌) :
    vtx i (f.app _ σ) = f.app _ (vtx i σ) :=
  (NatTrans.naturality_apply f _ σ).symm

/-- A diagram in `Δ[1]` increases along simplices. -/
theorem val_p_mono {n : ℕ} (κ : seqIndex.{u} _⦋n⦌) {i j : Fin (n + 1)} (h : i ≤ j) :
    val (p.app _ (vtx i κ)) ≤ val (p.app _ (vtx j κ)) := by
  have := val_vtx_mono (p.app _ κ) h
  rwa [vtx_app, vtx_app] at this

/-- The edge `0 ⟶ 1` of `Δ[1]`. -/
abbrev ι₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := yonedaEquiv (𝟙 Δ[1])

/-- The vertices of `ι₁`. -/
theorem vtx_ι₁ (i : Fin 2) : vtx i ι₁.{u} = pt i := by
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  fin_cases i <;> rfl

/-- An edge of `Δ[1]` increases. -/
theorem val_edge_le (E : ((ihom (Δ[1] : SSet.{u})).obj (Δ[1] : SSet.{u})) _⦋0⦌) :
    val (evv (pt 0) E) ≤ val (evv (pt 1) E) := by
  have := val_evv_mono ι₁ (deg 1 E) (show (0 : Fin 2) ≤ 1 by decide)
  rwa [vtx_deg, vtx_deg, vtx_ι₁, vtx_ι₁] at this

/-- The diagram lies below the apex of every cocone. -/
theorem p_le_apex (d : (coconeSpace p) _⦋0⦌) (k : seqIndex.{u} _⦋0⦌) :
    val (p.app _ k) ≤ val (coconeApex d) :=
  (congrArg val (coconeLegs_zero p d k)).symm.le.trans
    ((val_edge_le _).trans (congrArg val (coconeLegs_one p d k)).le)

variable {p} in
/-- A cocone with apex the supremum lies below every cocone. -/
theorem apex_le_of_colim {c : (coconeSpace p) _⦋0⦌}
    (hc : coconeApex c = colim.app _ (diagramVertex p)) (d : (coconeSpace p) _⦋0⦌) :
    val (coconeApex c) ≤ val (coconeApex d) := by
  rw [hc, colim_app, val_pt]
  exact sup_le _ _ fun k => (congrArg val (evv_diagramVertex p k)).le.trans (p_le_apex p d k)

/-- The values `a` at `0` and `b` at `1`. -/
def stepVal (a b : Fin 2) (e : (Δ[1] : SSet.{u}) _⦋0⦌) : Fin 2 := if val e = 0 then a else b

/-- `stepVal` increases along simplices. -/
theorem stepVal_mono {a b : Fin 2} (hab : a ≤ b) {n : ℕ} (τ : (Δ[1] : SSet.{u}) _⦋n⦌)
    {i j : Fin (n + 1)} (h : i ≤ j) : stepVal a b (vtx i τ) ≤ stepVal a b (vtx j τ) := by
  have hτ := val_vtx_mono τ h
  unfold stepVal
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact hab
  · rw [h2] at hτ
    exact absurd (Fin.le_zero_iff.mp hτ) h1
  · exact le_rfl

/-- `stepVal` lies above `a`. -/
theorem le_stepVal {a b : Fin 2} (hab : a ≤ b) (e : (Δ[1] : SSet.{u}) _⦋0⦌) :
    a ≤ stepVal a b e := by
  unfold stepVal
  split_ifs
  · exact le_rfl
  · exact hab

/-- The values of the edge between two cocones, on legs. -/
noncomputable def edgeLegVal (a b : Fin 2)
    (x : ((Δ[1] : SSet.{u}) ⊗ (seqIndex.{u} ⊗ (Δ[1] : SSet.{u}))) _⦋0⦌) : Fin 2 :=
  if val x.1 = 0 then val (p.app _ x.2.1) else stepVal a b x.2.2

/-- `edgeLegVal` increases along simplices. -/
theorem edgeLegVal_mono {a b : Fin 2} (hab : a ≤ b) (hpa : ∀ k, val (p.app _ k) ≤ a) {n : ℕ}
    (x : ((Δ[1] : SSet.{u}) ⊗ (seqIndex.{u} ⊗ (Δ[1] : SSet.{u}))) _⦋n⦌) {i j : Fin (n + 1)}
    (h : i ≤ j) : edgeLegVal p a b (vtx i x) ≤ edgeLegVal p a b (vtx j x) := by
  obtain ⟨τ, κ, e⟩ := x
  have hτ := val_vtx_mono τ h
  change (if val (vtx i τ) = 0 then val (p.app _ (vtx i κ)) else stepVal a b (vtx i e)) ≤
    (if val (vtx j τ) = 0 then val (p.app _ (vtx j κ)) else stepVal a b (vtx j e))
  split_ifs with h1 h2 h2
  · exact val_p_mono p κ h
  · exact (hpa _).trans (le_stepVal hab _)
  · rw [h2] at hτ
    exact absurd (Fin.le_zero_iff.mp hτ) h1
  · exact stepVal_mono hab e h

/-- The legs of the edge between two cocones, uncurried. -/
noncomputable def edgeLegsU {a b : Fin 2} (hab : a ≤ b) (hpa : ∀ k, val (p.app _ k) ≤ a) :
    (Δ[1] : SSet.{u}) ⊗ (seqIndex.{u} ⊗ (Δ[1] : SSet.{u})) ⟶ Δ[1] :=
  toInterval _ (edgeLegVal p a b) fun _ x _ _ h => edgeLegVal_mono p hab hpa x h

/-- The legs of the edge between two cocones. -/
noncomputable def edgeLegs {a b : Fin 2} (hab : a ≤ b) (hpa : ∀ k, val (p.app _ k) ≤ a) :
    (Δ[1] : SSet.{u}) ⟶ (ihom seqIndex.{u}).obj (sHom Δ[1] (Δ[1] : SSet.{u})) :=
  curry (curry (edgeLegsU p hab hpa))

/-- The apices of the edge between two cocones. -/
noncomputable def edgeApex {a b : Fin 2} (hab : a ≤ b) : (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  toInterval _ (stepVal a b) fun _ τ _ _ h => stepVal_mono hab τ h

/-- The values of `edgeLegs`. -/
theorem evv_edgeLegs {a b : Fin 2} (hab : a ≤ b) (hpa : ∀ k, val (p.app _ k) ≤ a)
    (e t : (Δ[1] : SSet.{u}) _⦋0⦌) (k : seqIndex.{u} _⦋0⦌) :
    evv t (evv k ((edgeLegs p hab hpa).app _ e)) =
      pt (if val t = 0 then val (p.app _ k) else stepVal a b e) :=
  ((congrArg (evv t) (evv_curry (curry (edgeLegsU p hab hpa)) k e)).trans
    (evv_curry (edgeLegsU p hab hpa) t (k, e))).trans (toInterval_app _ _ _ _)

/-- `stepVal` at `0`. -/
theorem stepVal_zero (a b : Fin 2) : stepVal.{u} a b (pt 0) = a :=
  if_pos (val_pt.{u} 0)

/-- `stepVal` at `1`. -/
theorem stepVal_one (a b : Fin 2) : stepVal.{u} a b (pt 1) = b :=
  if_neg (by rw [val_pt.{u}]; decide)

/-- The pullback condition of a cocone, at the vertex. -/
theorem cocone_condition (w : (coconeSpace p) _⦋0⦌) :
    (lift ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 0))
      ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 1))).app _ (coconeLegs w) =
    (lift (const (diagramVertex (p ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero)))
      (curry (snd seqIndex.{u} Δ[1] ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero))).app _
        (coconeApex w) :=
  congrArg (fun φ => φ.app _ w) (pullback.condition (f :=
    lift ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 0))
      ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 1))))

/-- At an end of the edge, `edgeLegs` gives the legs of the cocone there. -/
theorem edgeLegs_app {a b : Fin 2} (hab : a ≤ b) (hpa : ∀ k, val (p.app _ k) ≤ a)
    (e : (Δ[1] : SSet.{u}) _⦋0⦌) (w : (coconeSpace p) _⦋0⦌)
    (hw : coconeApex w = pt (stepVal a b e)) : (edgeLegs p hab hpa).app _ e = coconeLegs w := by
  refine seq_vertex_ext fun k t => ?_
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  rw [evv_edgeLegs]
  fin_cases j
  · exact (pt_val _).trans (coconeLegs_zero p w k).symm
  · exact hw.symm.trans (coconeLegs_one p w k).symm

/-- The edge between two cocones whose apices are ordered. -/
noncomputable def coconeEdge (c d : (coconeSpace p) _⦋0⦌)
    (hab : val (coconeApex c) ≤ val (coconeApex d))
    (hpa : ∀ k, val (p.app _ k) ≤ val (coconeApex c)) : (Δ[1] : SSet.{u}) ⟶ coconeSpace p :=
  pullback.lift (edgeLegs p hab hpa) (edgeApex hab) (by
    refine vertexDetermined_tensor (A := Seq₀.{u}) (B := Seq₀.{u}) vertexDetermined_seq₀
      vertexDetermined_seq₀ _ _ fun e => ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
    fin_cases i
    · have h₁ := edgeLegs_app p hab hpa (pt 0) c
        ((pt_val _).symm.trans (congrArg pt (stepVal_zero _ _).symm))
      have h₂ : (edgeApex hab).app _ (pt 0) = coconeApex c :=
        ((toInterval_app _ _ _ _).trans (congrArg pt (stepVal_zero _ _))).trans (pt_val _)
      exact (congrArg (fun L => (lift ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 0))
        ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 1))).app _ L) h₁).trans
        ((cocone_condition p c).trans (congrArg (fun x => (lift
          (const (diagramVertex (p ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero)))
          (curry (snd seqIndex.{u} Δ[1] ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero))).app _ x)
          h₂.symm))
    · have h₁ := edgeLegs_app p hab hpa (pt 1) d
        ((pt_val _).symm.trans (congrArg pt (stepVal_one _ _).symm))
      have h₂ : (edgeApex hab).app _ (pt 1) = coconeApex d :=
        ((toInterval_app _ _ _ _).trans (congrArg pt (stepVal_one _ _))).trans (pt_val _)
      exact (congrArg (fun L => (lift ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 0))
        ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 1))).app _ L) h₁).trans
        ((cocone_condition p d).trans (congrArg (fun x => (lift
          (const (diagramVertex (p ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero)))
          (curry (snd seqIndex.{u} Δ[1] ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero))).app _ x)
          h₂.symm)))

/-- The edge between two cocones starts at the first. -/
theorem coconeEdge_zero (c d : (coconeSpace p) _⦋0⦌)
    (hab : val (coconeApex c) ≤ val (coconeApex d))
    (hpa : ∀ k, val (p.app _ k) ≤ val (coconeApex c)) :
    (coconeEdge p c d hab hpa).app _ (pt 0) = c :=
  pullback_vertex_ext
    ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ (ihom seqIndex.{u}).obj
        (sHom Δ[1] (Δ[1] : SSet.{u})) => φ.app _ (pt 0)) (pullback.lift_fst _ _ _)).trans
      (edgeLegs_app p hab hpa (pt 0) c
        ((pt_val _).symm.trans (congrArg pt (stepVal_zero _ _).symm))))
    ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ Δ[1] => φ.app _ (pt 0))
        (pullback.lift_snd _ _ _)).trans
      (((toInterval_app _ _ _ _).trans (congrArg pt (stepVal_zero _ _))).trans (pt_val _)))

/-- The edge between two cocones ends at the second. -/
theorem coconeEdge_one (c d : (coconeSpace p) _⦋0⦌)
    (hab : val (coconeApex c) ≤ val (coconeApex d))
    (hpa : ∀ k, val (p.app _ k) ≤ val (coconeApex c)) :
    (coconeEdge p c d hab hpa).app _ (pt 1) = d :=
  pullback_vertex_ext
    ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ (ihom seqIndex.{u}).obj
        (sHom Δ[1] (Δ[1] : SSet.{u})) => φ.app _ (pt 1)) (pullback.lift_fst _ _ _)).trans
      (edgeLegs_app p hab hpa (pt 1) d
        ((pt_val _).symm.trans (congrArg pt (stepVal_one _ _).symm))))
    ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ Δ[1] => φ.app _ (pt 1))
        (pullback.lift_snd _ _ _)).trans
      (((toInterval_app _ _ _ _).trans (congrArg pt (stepVal_one _ _))).trans (pt_val _)))

variable {p} in
/-- The diagram lies below the supremum. -/
theorem p_le_of_colim {c : (coconeSpace p) _⦋0⦌}
    (hc : coconeApex c = colim.app _ (diagramVertex p)) (k : seqIndex.{u} _⦋0⦌) :
    val (p.app _ k) ≤ val (coconeApex c) := by
  rw [hc, colim_app, val_pt]
  exact (congrArg val (evv_diagramVertex p k)).symm.le.trans (le_sup _ k)

variable {p} in
/-- A cocone whose apex is the supremum is a colimit cocone: it has an edge to every cocone, and
the cocone quasi-category is vertex-determined, so these mapping spaces are points. -/
theorem isColimitCocone_of_colim {c : (coconeSpace p) _⦋0⦌}
    (hc : coconeApex c = colim.app _ (diagramVertex p)) : IsColimitCocone c :=
  isHomInitial_of_edges (vertexDetermined_cocone p) fun d =>
    ⟨coconeEdge p c d (apex_le_of_colim hc d) (p_le_of_colim hc),
      coconeEdge_zero p c d _ _, coconeEdge_one p c d _ _⟩

end Cocones

/-- Check: the supremum of the constant sequence at `i` is `i`. -/
theorem sup_diagramVertex_const (i : Fin 2) :
    sup (diagramVertex (const (pt.{u} i) : seqIndex.{u} ⟶ Δ[1])) = i := by
  have hk : ∀ k, val (evv k (diagramVertex (const (pt.{u} i) : seqIndex.{u} ⟶ Δ[1]))) = i :=
    fun k => (congrArg val ((evv_diagramVertex _ k).trans (const_app_zero _ k))).trans
      (val_pt.{u} i)
  refine le_antisymm (sup_le _ _ fun k => (hk k).le) ?_
  exact (hk (nerveEquiv.symm (ULift.up 0))).symm.le.trans (le_sup _ _)

/-- Check: the colimit functor is not constant; the constant sequence at `i` has colimit `i`. -/
theorem colim_diagramVertex_const (i : Fin 2) :
    colim.app _ (diagramVertex (const (pt.{u} i) : seqIndex.{u} ⟶ Δ[1])) = pt i := by
  rw [colim_app, sup_diagramVertex_const]

/-- **Model** (the two-element lattice `{0 < 1}`, a compactly generated ∞-category,
Lurie, Higher Algebra, Example 6.1.1.9, pdf p. 1016): a sequential colimit functor on
`Δ[1] = N({0 < 1})`. `colim` sends a sequence `F : N(ℤ≥0) ⟶ Δ[1]` to its supremum, the natural
cocone has leg `F k ⟶ sup F` at `k`, and each such cocone is initial in the cocone
quasi-category (it has an edge to every cocone, and the mapping spaces there are points). -/
noncomputable def intervalSequentialColimitFunctor :
    SequentialColimitFunctor (Δ[1] : SSet.{u}) where
  colim := colim
  cocone := cocone
  cocone_src := cocone_src
  cocone_tgt := cocone_tgt
  isColimit _ _ hc _ := isColimitCocone_of_colim hc

end QT.Witnesses.AlgebraicTopology.Quasicategory.Stable.Stabilization
