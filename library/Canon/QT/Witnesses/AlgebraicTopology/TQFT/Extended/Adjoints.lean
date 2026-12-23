import Canon.AlgebraicTopology.TQFT.Extended.Duals
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping
import Canon.AlgebraicTopology.SimplicialCategory.FreeAdjunction
import Canon.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Preorder

namespace QT.Witnesses.AlgebraicTopology.TQFT.Extended.Adjoints

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval Topology
open CategoryTheory.NFoldSimplicialObject

/-- Identities are weak homotopy equivalences. -/
theorem weq_id (X : DeltaGenerated.{0}) : DeltaGenerated.weakHomotopyEquivalences (𝟙 X) := by
  refine ⟨⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩, fun n x => ⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩⟩
  · induction a
    induction b
    exact h
  · induction b
    rfl
  · revert h
    exact Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun _ _ h => h
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) b
      fun _ => rfl

/-- The unit interval is path connected. -/
theorem pathConnectedSpace_unitInterval : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)

/-- A bijection onto a space in which every path is constant is a weak equivalence. -/
theorem weq_of_bijective {A B : DeltaGenerated.{0}} (f : A ⟶ B)
    (hB : ∀ a b : B, Joined a b → a = b) (hf : Function.Bijective f.hom.hom) :
    DeltaGenerated.weakHomotopyEquivalences f := by
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => ?_
    induction b with | mk b => ?_
    exact congrArg _ (hf.1 (hB _ _ (Quotient.exact h)))
  · induction b with | mk b => ?_
    obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨.mk a, rfl⟩
  · induction a using Quotient.inductionOn' with | h p => ?_
    induction b using Quotient.inductionOn' with | h q => ?_
    obtain ⟨H⟩ := Quotient.exact h
    have hpq : p = q := Subtype.ext (ContinuousMap.ext fun c => hf.1 (hB _ _
      ⟨⟨⟨fun t => H (t, c), by fun_prop⟩, H.apply_zero c, H.apply_one c⟩⟩))
    rw [hpq]
  · induction b using Quotient.inductionOn' with | h q => ?_
    let c₀ : Fin n → I := fun _ => 0
    have : PathConnectedSpace I := pathConnectedSpace_unitInterval
    have hq : ∀ c, q c = q c₀ := fun c => hB _ _
      ((PathConnectedSpace.joined c c₀).map q.1.continuous)
    obtain ⟨a, ha⟩ := hf.2 (q c₀)
    refine ⟨Quotient.mk' ⟨ContinuousMap.const _ a, fun t ht => hf.1 ?_⟩, ?_⟩
    · exact ha.trans ((hq t).symm.trans (q.2 t ht))
    · refine congrArg (Quotient.mk' (s := GenLoop.Homotopic.setoid (Fin n) (f.hom.hom x)))
        (Subtype.ext (ContinuousMap.ext fun c => ?_))
      exact ha.trans (hq c).symm

/-- In the Delta-generated coreflection of a discrete space every path is constant. -/
theorem eq_of_joined_discrete {Y : Type}
    (a b : TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Y)) (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  have := PreconnectedSpace.constant (Y := TopCat.discrete.obj Y) (α := I) inferInstance
    ((DeltaGenerated.coreflectorAdjunction.counit.app (TopCat.discrete.obj Y)).hom.comp
      γ.toContinuousMap).continuous (x := 0) (y := 1)
  simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, γ.source, γ.target] at this
  exact this

/-- In the Delta-generated coreflection of a space whose paths are constant, every path
is constant. -/
theorem eq_of_joined_coreflect {T : TopCat.{0}} (hT : ∀ a b : T, Joined a b → a = b)
    (a b : TopCat.toDeltaGenerated.obj T) (h : Joined a b) : a = b :=
  hT a b (h.map (DeltaGenerated.coreflectorAdjunction.counit.app T).hom.continuous)

/-- The class `[f] ∈ π₀ Map(x, y)` of an edge with endpoints `(x, y)`. -/
def cls (X : SimplicialObject TopCat.{0}) (f : X _⦋1⦌) {x y : X _⦋0⦌}
    (h : (X.δ 1 f, X.δ 0 f) = (x, y)) : ZerothHomotopy (X.MappingSpace x y) :=
  ZerothHomotopy.mk (ContinuousMap.toHomotopyPullback ((X.δ 1).hom.prodMk (X.δ 0).hom)
    (ContinuousMap.const PUnit (x, y)) ⟨(f, PUnit.unit), h⟩)

/-- Every 2-simplex witnesses the composite of its faces. -/
theorem composes_of_faces (X : SimplicialObject TopCat.{0}) (s : X _⦋2⦌) {x y z : X _⦋0⦌}
    {a : ZerothHomotopy (X.MappingSpace x y)} {b : ZerothHomotopy (X.MappingSpace y z)}
    {c : ZerothHomotopy (X.MappingSpace x z)} (ha : X.IsClassOf (X.δ 2 s) a)
    (hb : X.IsClassOf (X.δ 0 s) b) (hc : X.IsClassOf (X.δ 1 s) c) : X.Composes a b c := by
  obtain ⟨h₁, rfl⟩ := ha
  obtain ⟨h₂, rfl⟩ := hb
  obtain ⟨h₃, rfl⟩ := hc
  exact ⟨s, ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 2 s, PUnit.unit), h₁⟩,
    ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 0 s, PUnit.unit), h₂⟩,
    ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 1 s, PUnit.unit), h₃⟩, rfl, rfl, rfl,
    fun _ => ⟨(congrArg Prod.fst h₁).trans (congrArg Prod.fst h₃).symm,
      (congrArg Prod.snd h₁).trans (congrArg Prod.fst h₂).symm,
      (congrArg Prod.snd h₂).trans (congrArg Prod.snd h₃).symm⟩, rfl, rfl, rfl⟩

/-- Identities `s₀ x` are invertible in every simplicial space. -/
theorem isInvertible_σ (X : SimplicialObject TopCat.{0}) (x : X _⦋0⦌) :
    X.IsInvertible (X.σ 0 x) := by
  have h₀ : X.δ 0 (X.σ 0 x) = x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_self (n := 0) (i := 0)) x
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have h₁ : X.δ 1 (X.σ 0 x) = x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_succ (n := 0) (i := 0)) x
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have k₀ : X.δ 0 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_self (n := 1) (i := 0)) (X.σ 0 x)
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have k₁ : X.δ 1 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_succ (n := 1) (i := 0)) (X.σ 0 x)
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have k₂ : X.δ 2 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by
    have := ConcreteCategory.congr_hom
      (X.δ_comp_σ_of_gt (n := 0) (i := 1) (j := 0) (by decide)) (X.σ 0 x)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h₁] at this
    exact this
  have hx : (X.δ 1 (X.σ 0 x), X.δ 0 (X.σ 0 x)) = (x, x) := Prod.ext h₁ h₀
  have ha : X.IsClassOf (X.σ 0 x) (cls X _ hx) := ⟨hx, rfl⟩
  have hc : X.Composes (cls X _ hx) (cls X _ hx) (cls X _ hx) :=
    composes_of_faces X _ (by rw [k₂]; exact ha) (by rw [k₀]; exact ha) (by rw [k₁]; exact ha)
  exact ⟨x, x, _, _, _, _, ha, ha, ha, hc, hc⟩

variable (P : Type) [PartialOrder P]

/-- The nerve of a poset `P`: `k`-simplices are monotone maps `[k] → P`. -/
abbrev nerveP : SimplexCategoryᵒᵖ ⥤ Type :=
  { obj := fun k => Fin (k.unop.len + 1) →o P
    map := fun f => TypeCat.ofHom fun v => v.comp f.unop.toOrderHom
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- The nerve of `P` as a simplicial space with discrete levels. -/
abbrev nerveSp : SimplexCategoryᵒᵖ ⥤ DeltaGenerated.{0} :=
  nerveP P ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- The nerve of `P`, read as a simplicial object of `TopCat`. -/
abbrev nerveTop : SimplicialObject TopCat.{0} :=
  nerveSp P ⋙ DeltaGenerated.deltaGeneratedToTop

variable {P}

/-- A `k`-simplex of the nerve as a monotone map `[k] → P`. -/
def sval {k : ℕ} (v : nerveTop P _⦋k⦌) : Fin (k + 1) →o P := v

/-- Every path in a level of the nerve is constant. -/
theorem nerveTop_joined {k : ℕ} (a b : nerveTop P _⦋k⦌) (h : Joined a b) : a = b :=
  eq_of_joined_discrete (Y := Fin (k + 1) →o P) a b h

/-- A map `I → X_k` into the nerve is constant. -/
theorem nerveTop_const {k : ℕ} (γ : C(I, nerveTop P _⦋k⦌)) (t : I) : γ t = γ 0 := by
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  exact nerveTop_joined _ _ ((PathConnectedSpace.joined t 0).map γ.continuous)

/-- The source vertex of an edge. -/
theorem sval_δ_one (f : nerveTop P _⦋1⦌) : sval ((nerveTop P).δ 1 f) 0 = sval f 0 := rfl

/-- The target vertex of an edge. -/
theorem sval_δ_zero (f : nerveTop P _⦋1⦌) : sval ((nerveTop P).δ 0 f) 0 = sval f 1 := rfl

/-- Vertices are determined by their value. -/
theorem vertex_ext {x y : nerveTop P _⦋0⦌} (h : sval x 0 = sval y 0) : x = y := by
  have h' : ∀ i : Fin 1, sval x i = sval y i := fun i => by rw [Fin.fin_one_eq_zero i]; exact h
  exact (OrderHom.ext _ _ (funext h') : sval x = sval y)

/-- Two edges with the same vertices are equal. -/
theorem edge_ext {f g : nerveTop P _⦋1⦌} (h₀ : sval f 0 = sval g 0)
    (h₁ : sval f 1 = sval g 1) : f = g := by
  have h' : ∀ i : Fin 2, sval f i = sval g i := fun i => by
    fin_cases i
    exacts [h₀, h₁]
  exact (OrderHom.ext _ _ (funext h') : sval f = sval g)

/-- An invertible edge of the nerve of a poset has equal endpoints. -/
theorem sval_eq_of_isInvertible (f : nerveTop P _⦋1⦌) (hf : (nerveTop P).IsInvertible f) :
    sval f 0 = sval f 1 := by
  obtain ⟨x, y, a, b, -, -, ⟨hf, -⟩, -, -, -, -⟩ := hf
  obtain ⟨q, -⟩ := Quotient.exists_rep b
  obtain ⟨⟨γ, g, _⟩, hγ₀, hγ₁⟩ := q
  have e₁ : (γ 0).1 = (γ 1).1 := nerveTop_joined _ _
    ⟨⟨⟨fun t => (γ t).1, by fun_prop⟩, rfl, rfl⟩⟩
  have e₂ : (γ 0).2 = (γ 1).2 := nerveTop_joined _ _
    ⟨⟨⟨fun t => (γ t).2, by fun_prop⟩, rfl, rfl⟩⟩
  rw [hγ₀, hγ₁] at e₁ e₂
  have hx := congrArg (fun v => sval v 0) (congrArg Prod.fst hf)
  have hy := congrArg (fun v => sval v 0) (congrArg Prod.snd hf)
  have g₀ := congrArg (fun v => sval v 0) e₁
  have g₁ := congrArg (fun v => sval v 0) e₂
  simp only [sval_δ_one, sval_δ_zero] at hx hy g₀ g₁
  have g₀' : sval g 0 = sval y 0 := g₀
  have g₁' : sval g 1 = sval x 0 := g₁
  have hg : sval g 0 ≤ sval g 1 := (sval g).monotone (by decide)
  refine le_antisymm ((sval f).monotone (by decide)) ?_
  rw [hx, hy, ← g₀', ← g₁']
  exact hg

/-- The discrete nerve of a poset is a Segal space. -/
theorem isSegalSpace_nerveTop : (nerveTop P).IsSegalSpace := by
  intro m
  refine weq_of_bijective _ (eq_of_joined_coreflect fun a b ⟨γ⟩ => ?_) ⟨fun s s' h => ?_, ?_⟩
  · refine Subtype.ext (Prod.ext (funext fun i => nerveTop_joined _ _
      (Joined.map ⟨γ⟩ (f := fun e => e.1.1 i) (by fun_prop))) (funext fun i =>
        ContinuousMap.ext fun t => nerveTop_joined _ _
          (Joined.map ⟨γ⟩ (f := fun e => e.1.2 i t) (by fun_prop))))
  · have he : ∀ i : Fin (m + 1),
        (nerveTop P).map (mkOfSucc i).op s = (nerveTop P).map (mkOfSucc i).op s' :=
      fun i => congrFun (congrArg Prod.fst (congrArg Subtype.val h)) i
    have hj : ∀ j, sval s j = sval s' j := fun j => by
      induction j using Fin.cases with
      | zero => exact congrArg (fun v : nerveTop P _⦋1⦌ => sval v 0) (he 0)
      | succ i => exact congrArg (fun v : nerveTop P _⦋1⦌ => sval v 1) (he i)
    exact (OrderHom.ext _ _ (funext hj) : sval s = sval s')
  · rintro ⟨⟨e, γ⟩, hγ⟩
    have hv : ∀ k : Fin m, sval (e k.castSucc) 1 = sval (e k.succ) 0 := fun k => by
      have h := nerveTop_const (γ k) 1
      rw [(hγ k).1, (hγ k).2] at h
      exact (congrArg (fun v => sval v 0) h).symm
    let F : Fin (m + 2) → P := Fin.cases (sval (e 0) 0) (fun i => sval (e i) 1)
    have hF : ∀ i : Fin (m + 1), F i.castSucc = sval (e i) 0 := fun i => by
      induction i using Fin.cases with
      | zero => rfl
      | succ k => exact hv k
    have hmono : Monotone F := Fin.monotone_iff_le_succ.2 fun i => by
      rw [hF]
      exact (sval (e i)).monotone (by decide)
    let s : nerveTop P _⦋m + 1⦌ := (⟨F, hmono⟩ : Fin (m + 2) →o P)
    have hedge : ∀ i : Fin (m + 1), (nerveTop P).map (mkOfSucc i).op s = e i := fun i =>
      edge_ext (hF i) rfl
    refine ⟨s, Subtype.ext (Prod.ext (funext hedge) (funext fun i =>
      ContinuousMap.ext fun t => ?_))⟩
    change (nerveTop P).δ 0 ((nerveTop P).map (mkOfSucc i.castSucc).op s) = γ i t
    rw [hedge, nerveTop_const (γ i) t, (hγ i).1]

/-- The discrete nerve of a poset is complete (its invertible edges are degenerate). -/
theorem isComplete_nerveTop : (nerveTop P).IsComplete := by
  refine ⟨fun x => isInvertible_σ _ x, weq_of_bijective _
    (eq_of_joined_coreflect fun a b h => Subtype.ext (nerveTop_joined _ _
      (h.map continuous_subtype_val))) ⟨fun x y h => vertex_ext
        (congrArg (fun v : (nerveTop P).invertibles => sval v.1 0) h), ?_⟩⟩
  rintro ⟨f, hf⟩
  exact ⟨(nerveTop P).δ 1 f, Subtype.ext (edge_ext rfl (sval_eq_of_isInvertible f hf))⟩

variable (P) in
/-- The constant simplicial space at the level `c` of the nerve of `P`. -/
abbrev constTop (c : SimplexCategoryᵒᵖ) : SimplicialObject TopCat.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj c ⋙ nerveTop P

/-- The constant simplicial space at a level of the nerve is a Segal space. -/
theorem isSegalSpace_const (c : SimplexCategoryᵒᵖ) :
    SimplicialObject.IsSegalSpace (constTop P c) := by
  intro m
  have hj : ∀ a b : (nerveTop P).obj c, Joined a b → a = b := fun a b h =>
    eq_of_joined_discrete (Y := Fin (c.unop.len + 1) →o P) a b h
  refine weq_of_bijective _ (eq_of_joined_coreflect fun a b ⟨γ⟩ => ?_) ⟨fun s s' h => ?_, ?_⟩
  · refine Subtype.ext (Prod.ext (funext fun i => hj _ _
      (Joined.map ⟨γ⟩ (f := fun e => e.1.1 i) (by fun_prop))) (funext fun i =>
        ContinuousMap.ext fun t => hj _ _
          (Joined.map ⟨γ⟩ (f := fun e => e.1.2 i t) (by fun_prop))))
  · exact congrFun (congrArg Prod.fst (congrArg Subtype.val h)) 0
  · rintro ⟨⟨e, γ⟩, hγ⟩
    have hγc : ∀ (i : Fin m) t, γ i t = γ i 0 := fun i t => by
      have : PathConnectedSpace I := pathConnectedSpace_unitInterval
      exact hj _ _ ((PathConnectedSpace.joined t 0).map (γ i).continuous)
    have hv : ∀ k : Fin m, e k.castSucc = e k.succ := fun k => by
      have h := hγc k 1
      rw [(hγ k).1, (hγ k).2] at h
      exact h.symm
    have he : ∀ i : Fin (m + 1), e i = e 0 := fun i => by
      induction i using Fin.induction with
      | zero => rfl
      | succ k ih => rw [← hv k, ih]
    refine ⟨e 0, Subtype.ext (Prod.ext (funext fun i => (he i).symm) (funext fun i =>
      ContinuousMap.ext fun t => ?_))⟩
    change e 0 = γ i t
    rw [hγc, (hγ i).1]
    exact (he _).symm

/-- In the constant simplicial space at a level of the nerve every edge is invertible. -/
theorem isInvertible_const (c : SimplexCategoryᵒᵖ)
    (f : (constTop P c) _⦋1⦌) :
    SimplicialObject.IsInvertible (constTop P c) f :=
  isInvertible_σ (constTop P c) f

/-- The constant simplicial space at a level of the nerve is complete. -/
theorem isComplete_const (c : SimplexCategoryᵒᵖ) :
    SimplicialObject.IsComplete (constTop P c) := by
  have hj : ∀ a b : (nerveTop P).obj c, Joined a b → a = b := fun a b h =>
    eq_of_joined_discrete (Y := Fin (c.unop.len + 1) →o P) a b h
  refine ⟨fun x => isInvertible_σ _ x, weq_of_bijective _
    (eq_of_joined_coreflect fun a b h => Subtype.ext (hj _ _
      (h.map continuous_subtype_val))) ⟨fun x y h => congrArg Subtype.val h, ?_⟩⟩
  rintro ⟨f, hf⟩
  exact ⟨f, rfl⟩

variable (P) in
/-- The (∞,2)-category of a poset `P` with only identity 2-morphisms: the 2-fold simplicial space
`B_{k,l} = N(P)_k`, the discrete nerve in the first direction, constant in the second. -/
abbrev horiz : NFoldSimplicialObject 2 DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ nerveSp P

/-- A point of `horiz P` as a monotone map. -/
def hval {t : Fin 2 → SimplexCategoryᵒᵖ} (v : (horiz P).obj t) :
    Fin ((t 0).unop.len + 1) →o P := v

/-- Slices of `horiz P` in direction `p` are the nerve (`p = 0`) or constant. -/
theorem horiz_slice (G : Fin 2 → (SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ)) :
    Functor.pi' G ⋙ horiz P ⋙ DeltaGenerated.deltaGeneratedToTop = G 0 ⋙ nerveTop P := rfl

/-- A simplicial space `F ⋙ N(P)` with `F` the identity or constant is a complete Segal
space. -/
theorem isCompleteSegalSpace_slice {F : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ}
    (hF : F = 𝟭 _ ∨ ∃ c, F = (Functor.const _).obj c) :
    SimplicialObject.IsSegalSpace (F ⋙ nerveTop P) ∧
      SimplicialObject.IsComplete (F ⋙ nerveTop P) := by
  obtain rfl | ⟨c, rfl⟩ := hF
  · exact ⟨isSegalSpace_nerveTop (P := P), isComplete_nerveTop (P := P)⟩
  · exact ⟨isSegalSpace_const (P := P) c, isComplete_const (P := P) c⟩

variable (P) in
/-- The 2-fold nerve of a poset is a complete 2-fold Segal space. -/
theorem isCompleteSegalSpace_horiz : NFoldSimplicialObject.IsCompleteSegalSpace (horiz P) := by
  refine ⟨⟨fun p k => ?_, fun p k => ?_⟩, fun p k => ?_⟩
  · rw [horiz_slice]
    refine (isCompleteSegalSpace_slice ?_).1
    split_ifs
    exacts [Or.inl rfl, Or.inr ⟨_, rfl⟩]
  · intro k'
    fin_cases p
    · show DeltaGenerated.weakHomotopyEquivalences ((nerveSp P).map (𝟙 (op ⦋0⦌)))
      rw [CategoryTheory.Functor.map_id]
      exact weq_id _
    · show DeltaGenerated.weakHomotopyEquivalences ((nerveSp P).map (𝟙 (k 0)))
      rw [CategoryTheory.Functor.map_id]
      exact weq_id _
  · rw [horiz_slice]
    refine (isCompleteSegalSpace_slice ?_).2
    split_ifs
    exacts [Or.inl rfl, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩]

variable (P) in
/-- The 2-fold nerve of a poset as an (∞,2)-category. -/
abbrev horizCat : InftyNCategory.{0} 2 := ⟨horiz P, isCompleteSegalSpace_horiz P⟩

/-- The level `([1],[0],…,[0])` of 1-morphisms. -/
abbrev levelOne (m : ℕ) : Fin (m + 2) → SimplexCategoryᵒᵖ :=
  Fin.cons (op ⦋1⦌) fun _ => op ⦋0⦌

/-- The face maps from 1-morphisms to objects (`j = 1`: source, `j = 0`: target). -/
def face (m : ℕ) (j : Fin 2) : levelOne m ⟶ fun _ => op ⦋0⦌ :=
  fun i => Fin.cases (motive := fun i => levelOne m i ⟶ op ⦋0⦌) (SimplexCategory.δ j).op
    (fun _ => 𝟙 _) i

/-- `a → b` is joined by a 1-morphism of `X`. -/
def Edge {m : ℕ} (X : NFoldSimplicialObject (m + 2) DeltaGenerated.{0})
    (a b : X.obj fun _ => op ⦋0⦌) : Prop :=
  ∃ f : X.obj (levelOne m), X.map (face m 1) f = a ∧ X.map (face m 0) f = b

/-- The objects of `X`, preordered by reachability along 1-morphisms. -/
def Reach {m : ℕ} (X : NFoldSimplicialObject (m + 2) DeltaGenerated.{0}) : Type :=
  X.obj fun _ => op ⦋0⦌

instance {m : ℕ} (X : NFoldSimplicialObject (m + 2) DeltaGenerated.{0}) :
    Preorder (Reach X) where
  le := Relation.ReflTransGen (Edge X)
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

/-- The homotopy 2-category used: the locally discrete bicategory on the reachability preorder
of the objects (1-morphisms up to 2-isomorphism are recorded only by reachability). For a
posetal (∞,2)-category with only identity 2-morphisms, such as `horiz P`, this is its homotopy
2-category, the poset `P` as a locally discrete 2-category. -/
abbrev ho₂Reach : ∀ {m : ℕ}, NFoldSimplicialObject (m + 2) DeltaGenerated.{0} → Type :=
  fun X => LocallyDiscrete (Reach X)

/-- In a locally discrete bicategory on a preorder, 1-morphisms back and forth are adjoint. -/
def adjunctionLoc {α : Type} [Preorder α] {x y : LocallyDiscrete α} (f : x ⟶ y)
    (g : y ⟶ x) : Bicategory.Adjunction f g where
  unit := eqToHom (Discrete.ext (Subsingleton.elim _ _))
  counit := eqToHom (Discrete.ext (Subsingleton.elim _ _))
  left_triangle := Subsingleton.elim _ _
  right_triangle := Subsingleton.elim _ _

/-- A 1-morphism `x → y` of the reachability 2-category has both adjoints if `y ≤ x`. -/
theorem adjoints_of_le {α : Type} [Preorder α] {x y : LocallyDiscrete α} (f : x ⟶ y)
    (h : y.as ≤ x.as) : Bicategory.IsLeftAdjoint f ∧ Bicategory.IsRightAdjoint f :=
  ⟨Bicategory.IsLeftAdjoint.mk (adjunctionLoc f (homOfLE h).toLoc),
    Bicategory.IsRightAdjoint.mk (adjunctionLoc (homOfLE h).toLoc f)⟩

/-- A 1-morphism with a right adjoint in the reachability 2-category has a way back. -/
theorem le_of_isLeftAdjoint {α : Type} [Preorder α] {x y : LocallyDiscrete α} (f : x ⟶ y)
    (h : Bicategory.IsLeftAdjoint f) : y.as ≤ x.as := by
  obtain ⟨⟨⟨g, _⟩⟩⟩ := h
  exact leOfHom g.as

/-- Maps of 2-fold simplicial spaces carry 1-morphisms to 1-morphisms. -/
theorem Edge.map {m : ℕ} {X Y : NFoldSimplicialObject (m + 2) DeltaGenerated.{0}} (φ : X ⟶ Y)
    {a b : X.obj fun _ => op ⦋0⦌} (h : Edge X a b) : Edge Y (φ.app _ a) (φ.app _ b) := by
  obtain ⟨f, rfl, rfl⟩ := h
  refine ⟨φ.app _ f, ?_, ?_⟩
  · exact (NatTrans.naturality_apply φ (face m 1) f).symm
  · exact (NatTrans.naturality_apply φ (face m 0) f).symm

/-- Maps of 2-fold simplicial spaces preserve reachability. -/
theorem reach_map {m : ℕ} {X Y : NFoldSimplicialObject (m + 2) DeltaGenerated.{0}} (φ : X ⟶ Y)
    {a b : X.obj fun _ => op ⦋0⦌} (h : Relation.ReflTransGen (Edge X) a b) :
    Relation.ReflTransGen (Edge Y) (φ.app _ a) (φ.app _ b) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (e.map φ)

/-- In `horiz P`, a 1-morphism goes up in `P`. -/
theorem Edge.le {a b : (horiz P).obj fun _ => op ⦋0⦌} (h : Edge (horiz P) a b) :
    hval a 0 ≤ hval b 0 := by
  obtain ⟨f, rfl, rfl⟩ := h
  exact (hval f).monotone (by decide)

/-- In `horiz P`, reachability goes up in `P`. -/
theorem reach_le {a b : (horiz P).obj fun _ => op ⦋0⦌}
    (h : Relation.ReflTransGen (Edge (horiz P)) a b) : hval a 0 ≤ hval b 0 := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans e.le

/-- Points of `horiz P` at level `(0, 0)` are determined by their value. -/
theorem hvertex_ext {a b : (horiz P).obj fun _ => op ⦋0⦌} (h : hval a 0 = hval b 0) :
    a = b := by
  have h' : ∀ i : Fin 1, hval a i = hval b i := fun i => by
    rw [Fin.fin_one_eq_zero i]; exact h
  exact (OrderHom.ext _ _ (funext h') : hval a = hval b)

/-- The two-point set with the discrete order (`a ≤ b` iff `a = b`). -/
def Disc : Type := Fin 2

instance : PartialOrder Disc where
  le := Eq
  le_refl := Eq.refl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- The inclusion of the discrete poset on `{0, 1}` into `[1] = {0 < 1}`. -/
def incl : Disc →o Fin 2 :=
  ⟨fun x => (x : Fin 2), fun _ _ h => le_of_eq (α := Fin 2) h⟩

/-- The induced map of nerves. -/
def nerveIncl : nerveP Disc ⟶ nerveP (Fin 2) where
  app _ := TypeCat.ofHom fun v => incl.comp v
  naturality _ _ _ := rfl

/-- The inclusion `B(dC) = horiz Disc ↪ horiz [1] = B`. -/
def ιHoriz : horiz Disc ⟶ horiz (Fin 2) :=
  Functor.whiskerLeft (Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0)
    (Functor.whiskerRight nerveIncl (TopCat.discrete ⋙ TopCat.toDeltaGenerated))

/-- In `horiz Disc` every 1-morphism is an identity on objects. -/
theorem edge_eq_disc {a b : (horiz Disc).obj fun _ => op ⦋0⦌} (h : Edge (horiz Disc) a b) :
    a = b :=
  hvertex_ext h.le

end QT.Witnesses.AlgebraicTopology.TQFT.Extended.Adjoints
