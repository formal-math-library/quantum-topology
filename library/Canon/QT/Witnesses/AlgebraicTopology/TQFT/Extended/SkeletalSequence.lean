import Canon.AlgebraicTopology.TQFT.Extended.SkeletalSequence
import Canon.AlgebraicTopology.TQFT.Extended.SkeletalSequence.Sanity

open CategoryTheory MonoidalCategory Opposite Simplicial SimplexCategory Topology unitInterval
open NFoldSimplicialObject SkeletalSequenceSanity SSet

namespace QT.Witnesses.AlgebraicTopology.TQFT.Extended.SkeletalSequence

section Deloop

variable (A : Type) [AddCommGroup A]

/-- The one-object category `BA` of a discrete abelian group. -/
abbrev BA := SingleObj (Multiplicative A)

/-- The delooping `BBA`: the nerve of `BA` in the first direction, constant in the other two. -/
def deloopA : NFoldSimplicialObject 3 DeltaGenerated.{0} :=
  Pi.eval (fun _ : Fin 3 => SimplexCategoryᵒᵖ) 0 ⋙ nerve (BA A) ⋙ TopCat.discrete ⋙
    TopCat.toDeltaGenerated

/-- The object `∗` of `BBA`. -/
def star : (deloopA A).obj fun _ => op ⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star _)

variable {A} in
/-- The map of deloopings induced by a homomorphism. -/
def deloopMap {B : Type} [AddCommGroup B] (φ : A →+ B) : deloopA A ⟶ deloopA B :=
  Functor.whiskerLeft _ (Functor.whiskerRight
    (nerveMap (SingleObj.mapHom _ _ φ.toMultiplicative)) _)

instance : Subsingleton (ComposableArrows (BA A) 0) :=
  ⟨fun _ _ => ComposableArrows.ext₀ rfl⟩

end Deloop

/-- Paths in a discrete space are constant, so `C(I, D)` is discrete. -/
instance {D : Type*} [TopologicalSpace D] [DiscreteTopology D] : DiscreteTopology C(I, D) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun f => ?_
  have hf : ∀ t, f t = f 0 := fun t =>
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) f.continuous
  convert ContinuousMap.isOpen_setOfPred_mapsTo (X := I) isCompact_univ
    (isOpen_discrete {f 0}) using 1
  ext g
  refine ⟨fun h t _ => ?_, fun h => ContinuousMap.ext fun t => ?_⟩
  · rw [Set.mem_singleton_iff.1 h]; exact hf t
  · rw [hf, show g t = f 0 from h (Set.mem_univ t)]

section Gamma

/-- Segal's `Γ^op`, pointed sets `⟨l⟩ = Option (Fin l)` based at `none`. -/
abbrev GammaOp := InducedCategory Pointed fun l : ℕ => Pointed.of (none : Option (Fin l))

/-- The discrete Delta-generated space on a type. -/
abbrev disc (T : Type) : DeltaGenerated.{0} := TopCat.toDeltaGenerated.obj (TopCat.discrete.obj T)

instance (T : Type) : DiscreteTopology (TopCat.discrete.obj T) := ⟨rfl⟩

instance discreteTopology_disc (T : Type) : DiscreteTopology (disc T) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun a => ?_
  have := (isOpen_discrete ({a} : Set (TopCat.discrete.obj T))).preimage
    (WithGeneratedByTopology.continuous_equiv (X := fun n : ℕ => Fin n → ℝ)
      (Y := TopCat.discrete.obj T))
  exact this

/-- A map of discrete spaces. -/
def discMap {S T : Type} (g : S → T) : disc S ⟶ disc T :=
  TopCat.toDeltaGenerated.map (TopCat.discrete.map (TypeCat.ofHom g))

theorem discMap_ext {S T : Type} {f g : disc S ⟶ disc T} (h : ∀ s, f.hom.hom s = g.hom.hom s) :
    f = g :=
  ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext h))

variable {A : Type} [AddCommGroup A]

/-- Pushforward `A^l → A^k` along a pointed map, summing over fibres. -/
def push {l k : ℕ} (f : Option (Fin l) → Option (Fin k)) (a : Fin l → A) : Fin k → A :=
  fun j => ∑ i, if f (some i) = some j then a i else 0

theorem push_id {l : ℕ} (a : Fin l → A) : push id a = a := by
  funext j; simp [push]

theorem push_comp {l k r : ℕ} (f : Option (Fin l) → Option (Fin k))
    (g : Option (Fin k) → Option (Fin r)) (hg : g none = none) (a : Fin l → A) :
    push (g ∘ f) a = push g (push f a) := by
  funext j
  simp only [push, Function.comp_apply]
  have e : ∀ m : Fin k, (if g (some m) = some j then
      ∑ i, (if f (some i) = some m then a i else 0) else 0) =
      ∑ i, (if g (some m) = some j then (if f (some i) = some m then a i else 0) else 0) :=
    fun m => by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Option.eq_none_or_eq_some (f (some i)) with h | ⟨m₀, h⟩
  · simp [h, hg]
  · simp only [h]
    rw [Finset.sum_eq_single m₀ (fun m _ hm => by simp [Ne.symm hm]) (by simp)]
    simp

variable (A)

/-- The Γ-space `⟨l⟩ ↦ A^l` of discrete spaces. -/
def gammaSpace : GammaOp ⥤ DeltaGenerated.{0} where
  obj l := disc (Fin l → A)
  map f := discMap (push f.hom.toFun)
  map_id _ := discMap_ext fun a => push_id a
  map_comp _ g := discMap_ext fun a => push_comp _ _ g.hom.map_point a

/-- The Γ-object `⟨l⟩ ↦ A^l`, constant in `m` simplicial directions. -/
abbrev gammaObject (m : ℕ) : GammaOp ⥤ NFoldSimplicialObject m DeltaGenerated.{0} :=
  gammaSpace A ⋙ Functor.const (Fin m → SimplexCategoryᵒᵖ)

end Gamma

section Under

variable {A : Type} [AddCommGroup A] (x : (deloopA A).obj fun _ => op ⦋0⦌)

/-- The loop `a : ∗ → ∗` of `BBA`, as a point of `Ω_∗ BBA` at level `k`. -/
def loopPt (k : Fin 2 → SimplexCategoryᵒᵖ) (a : A) : homSpace (deloopA A) x x k :=
  ⟨(ContinuousMap.const _ (degen (deloopA A) x k),
    (ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _)
      (Multiplicative.ofAdd a) : ComposableArrows (BA A) 1),
    ContinuousMap.const _ (degen (deloopA A) x k)),
    rfl, Subsingleton.elim (α := ComposableArrows (BA A) 0) _ _,
    Subsingleton.elim (α := ComposableArrows (BA A) 0) _ _, rfl⟩

instance (k : Fin 2 → SimplexCategoryᵒᵖ) : DiscreteTopology (homSpace (deloopA A) x x k) := by
  have : DiscreteTopology ((level (deloopA A) 0).obj k) := discreteTopology_disc _
  have : DiscreteTopology ((level (deloopA A) 1).obj k) := discreteTopology_disc _
  infer_instance

/-- `A = X⟨1⟩ → Ω_∗ BBA`, `a ↦ (const, a, const)`. -/
def under : (gammaObject A 2).obj (1 : ℕ) ⟶ homObject (deloopA A) x x where
  app k := TopCat.toDeltaGenerated.map (TopCat.ofHom (X := TopCat.discrete.obj (Fin 1 → A))
    (Y := TopCat.of (homSpace (deloopA A) x x k))
    ⟨fun a : Fin 1 → A => loopPt x k (a 0), continuous_of_discreteTopology⟩)
  naturality k k' φ := by
    refine ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun a => ?_))
    refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => Subsingleton.elim
      (α := ComposableArrows (BA A) 0) _ _) (Prod.ext ?_ (ContinuousMap.ext fun t =>
        Subsingleton.elim (α := ComposableArrows (BA A) 0) _ _)))
    rfl

theorem injective_loopPt (k : Fin 2 → SimplexCategoryᵒᵖ) :
    Function.Injective (loopPt x k) := fun a b h => by
  have h1 := congrArg (fun p : homSpace (deloopA A) x x k =>
    ComposableArrows.hom (C := BA A) p.1.2.1) h
  exact Multiplicative.ofAdd.injective h1

theorem surjective_loopPt (k : Fin 2 → SimplexCategoryᵒᵖ) :
    Function.Surjective (loopPt x k) := fun p => by
  obtain ⟨X₀, X₁, f, hf⟩ := ComposableArrows.mk₁_surjective (C := BA A) p.1.2.1
  refine ⟨Multiplicative.toAdd f, Subtype.ext (Prod.ext (ContinuousMap.ext fun t =>
    Subsingleton.elim (α := ComposableArrows (BA A) 0) _ _) (Prod.ext ?_
      (ContinuousMap.ext fun t => Subsingleton.elim (α := ComposableArrows (BA A) 0) _ _)))⟩
  exact hf.symm

theorem under_mem : levelwiseWeakEquivalences 2 (under x) := fun k =>
  NFoldSegalSanity.weq_of_bijective _
    (NFoldSegalSanity.eq_of_joined_coreflect fun a b h => by
      obtain ⟨γ⟩ := h
      have : PathConnectedSpace I := NFoldSegalSanity.pathConnectedSpace_unitInterval
      have : DiscreteTopology (((deloopA A).homTop x x).obj k) :=
        inferInstanceAs (DiscreteTopology (homSpace (deloopA A) x x k))
      simpa [γ.source, γ.target] using
        PreconnectedSpace.constant (α := I) inferInstance γ.continuous (x := 0) (y := 1))
    ⟨fun a b h => funext fun i => by
        rw [Fin.fin_one_eq_zero i]; exact injective_loopPt x k h,
      fun p => by
        obtain ⟨a, ha⟩ := surjective_loopPt x k p
        exact ⟨fun _ => a, ha⟩⟩

end Under

section Seq

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)

/-- The symmetric monoidal functor `A → B` of a homomorphism, as a map of Γ-objects
`A^l → B^l`. -/
def gammaMap (m : ℕ) : gammaObject A m ⟶ gammaObject B m :=
  Functor.whiskerRight
    { app := fun l => discMap (fun a => φ ∘ a)
      naturality := fun l l' f => discMap_ext fun a => funext fun j => by
        show φ (push f.hom.toFun a j) = push f.hom.toFun (fun i => φ (a i)) j
        simp only [push, map_sum]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp }
    (Functor.const _)

/-- The diagram `BBA → BBB` of pointed deloopings of a homomorphism `φ : A → B`. -/
def seq : PointedDeloopingSequence.{0} 1 where
  deloop := Fin.cons (deloopA A) fun _ => deloopA B
  base := star A
  map := fun ⟨0, _⟩ => deloopMap φ

/-- The identifications `A ≃ Ω_∗ BBA` and `B ≃ Ω_∗ BBB` take `φ`, as a map of Γ-objects, to the
map of loops of `BBA → BBB`. -/
theorem gammaMap_under (x : (deloopA A).obj fun _ => op ⦋0⦌) :
    (gammaMap φ 2).app (1 : ℕ) ≫ under (A := B) _ =
      under x ≫ homObjectMap (deloopMap φ) x x :=
  NatTrans.ext (funext fun k =>
    ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun a => by
      refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => Subsingleton.elim
        (α := ComposableArrows (BA B) 0) _ _) (Prod.ext ?_ (ContinuousMap.ext fun t =>
          Subsingleton.elim (α := ComposableArrows (BA B) 0) _ _)))
      refine ComposableArrows.ext₁ (C := BA B) rfl rfl ?_
      first
      | exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      | (simp <;> rfl))))

end Seq

section Const

/-- The discrete simplicial set on a type: constant, every face and degeneracy the identity. -/
abbrev K (S : Type) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj S

variable {S T : Type}

/-- A map into a discrete simplicial set takes the value of any vertex of a simplex. -/
theorem app_eq_vertex {X : SSet.{0}} (f : X ⟶ K S) {m : ℕ} (x : X _⦋m⦌) (a : Fin (m + 1)) :
    f.app _ x = f.app _ (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ a).op x) :=
  (NatTrans.naturality_apply f _ x).symm

/-- A map out of a standard simplex into a discrete simplicial set is constant. -/
theorem stdSimplex_app_eq {N : ℕ} (τ : Δ[N] ⟶ K T) (m : SimplexCategoryᵒᵖ) (y : Δ[N].obj m) :
    τ.app m y = yonedaEquiv τ := by
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply τ]
  rfl

theorem horn_map_const {n : ℕ} {i : Fin (n + 3)} {m : ℕ} (x : Λ[n + 2, i] _⦋m⦌)
    (a : Fin (m + 1)) :
    Λ[n + 2, i].toSSet.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ a).op x =
      horn.const n i (x.1 a) (op ⦋0⦌) :=
  Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)

/-- All vertices of a horn `Λ[n+2, i]` take the same value in a discrete simplicial set: vertex
`j` is joined to vertex `i` by an edge of the horn. -/
theorem horn_vertex_eq {n : ℕ} {i : Fin (n + 3)} (f : (Λ[n + 2, i] : SSet.{0}) ⟶ K S)
    (j : Fin (n + 3)) :
    f.app _ (horn.const n i j (op ⦋0⦌)) = f.app _ (horn.const n i i (op ⦋0⦌)) := by
  have key : ∀ (a b : Fin (n + 3)) (hab : a ≤ b) (H : Finset.card {i, a, b} ≤ n + 2),
      f.app _ (horn.const n i a (op ⦋0⦌)) = f.app _ (horn.const n i b (op ⦋0⦌)) :=
    fun a b hab H => by
      have h0 := app_eq_vertex f (horn.edge (n + 2) i a b hab H) 0
      have h1 := app_eq_vertex f (horn.edge (n + 2) i a b hab H) 1
      rw [horn_map_const] at h0 h1
      exact h0.symm.trans h1
  have c1 : Finset.card {i, j, i} ≤ n + 2 := by
    rw [show ({i, j, i} : Finset (Fin (n + 3))) = {i, j} by ext; simp; tauto]
    exact Finset.card_le_two.trans (by omega)
  have c2 : Finset.card {i, i, j} ≤ n + 2 := by
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
    exact Finset.card_le_two.trans (by omega)
  rcases lt_trichotomy j i with h | rfl | h
  · exact key j i h.le c1
  · rfl
  · exact (key i j h.le c2).symm

/-- A horn in a discrete simplicial set is the restriction of the constant simplex at the value
of its vertex `i`. -/
theorem horn_eq_const {n : ℕ} {i : Fin (n + 3)} (f : (Λ[n + 2, i] : SSet.{0}) ⟶ K S) :
    Λ[n + 2, i].ι ≫ SSet.const (f.app _ (horn.const n i i (op ⦋0⦌))) = f := by
  ext m x
  induction m using Opposite.rec with | op m =>
  induction m using SimplexCategory.rec with | _ m =>
  refine (Eq.trans ?_ (app_eq_vertex f x 0).symm)
  rw [horn_map_const, horn_vertex_eq f (x.1 0)]
  rfl

/-- A map of discrete simplicial sets has the same component in every degree. -/
theorem app_K (p : K S ⟶ K T) (m : SimplexCategoryᵒᵖ) (x : S) :
    p.app m x = p.app (op ⦋0⦌) x :=
  (NatTrans.naturality_apply p (SimplexCategory.const ⦋0⦌ m.unop 0).op x).symm

/-- Every horn lifting problem against a map of discrete simplicial sets has a solution: the
constant simplex at the value of the horn. -/
theorem hasLift {n : ℕ} {i : Fin (n + 3)} (p : K S ⟶ K T) {f : (Λ[n + 2, i] : SSet.{0}) ⟶ K S}
    {τ : Δ[n + 2] ⟶ K T} (sq : CommSq f Λ[n + 2, i].ι p τ) : sq.HasLift :=
  ⟨⟨{ l := SSet.const (f.app _ (horn.const n i i (op ⦋0⦌)))
      fac_left := horn_eq_const f
      fac_right := by
        ext m y
        have hw := congrArg (fun g => g.app _ (horn.const n i i (op ⦋0⦌))) sq.w
        refine (app_K p m _).trans (hw.trans ?_)
        exact (stdSimplex_app_eq τ (op ⦋0⦌) (Λ[n + 2, i].ι.app _ (horn.const n i i (op ⦋0⦌)))).trans
          (stdSimplex_app_eq τ m y).symm }⟩⟩

instance quasicategory_K : Quasicategory (K S) :=
  ⟨fun _ _ f _ _ => ⟨_, (horn_eq_const f).symm⟩⟩

theorem innerFibrations_K (p : K S ⟶ K T) : innerFibrations p := by
  rintro _ _ _ ⟨i, -, -⟩
  exact ⟨fun sq => hasLift p sq⟩

/-- Every edge is coCartesian for a map of discrete simplicial sets. -/
theorem isCocartesianEdge_K (p : K S ⟶ K T) (e : K S _⦋1⦌) : IsCocartesianEdge p e :=
  fun _ _ _ _ sq => hasLift p sq

theorem isCocartesianFibration_K (p : K S ⟶ K T) : IsCocartesianFibration p :=
  ⟨innerFibrations_K p, fun x _ h =>
    ⟨x, rfl, (app_K p (op ⦋1⦌) x).trans h.symm, isCocartesianEdge_K p x⟩⟩

end Const

section Duals

/-- The tensor product `μ(a, b) = a + b` of the discrete simplicial set of an abelian group. -/
def Kadd (A : Type) [AddCommGroup A] : K A ⊗ K A ⟶ K A where
  app _ := TypeCat.ofHom fun p : A × A => p.1 + p.2

variable (A : Type)

/-- The homotopy category `h(K A)`. -/
abbrev hK := ((truncation 2).obj (K A)).HomotopyCategory

variable {A}

/-- The vertex `a ∈ A` of an object of `h(K A)`. -/
def val (X : hK A) : A := X.as.as

theorem hK_ext {X Y : hK A} (h : val X = val Y) : X = Y :=
  Truncated.HomotopyCategory.ext h

/-- Morphisms of `h(K A)` are identities: the only edges of `K A` are degenerate. -/
def idProp : MorphismProperty (hK A) := fun X Y f => ∃ h : X = Y, f = eqToHom h

instance : (idProp (A := A)).IsMultiplicative where
  id_mem X := ⟨rfl, rfl⟩
  comp_mem f g := by
    rintro ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, by simp⟩

theorem idProp_eq_top : idProp (A := A) = ⊤ :=
  Truncated.HomotopyCategory.morphismProperty_eq_top fun {x y} e => by
    obtain rfl : x = y := e.src_eq.symm.trans e.tgt_eq
    obtain rfl : e = .id x := by cases e; subst_vars; rfl
    exact ⟨rfl, by simp⟩

theorem eq_of_hom {X Y : hK A} (f : X ⟶ Y) : X = Y :=
  (show idProp f from idProp_eq_top.symm ▸ trivial).1

instance (X Y : hK A) : Subsingleton (X ⟶ Y) :=
  ⟨fun f g => by
    obtain ⟨rfl, rfl⟩ := (show idProp f from idProp_eq_top.symm ▸ trivial)
    obtain ⟨_, rfl⟩ := (show idProp g from idProp_eq_top.symm ▸ trivial)
    rfl⟩

variable [AddCommGroup A]

/-- The monoidal structure of `h(K A)`: `a ⊗ b = a + b`, unit `0`, a thin discrete category. -/
instance hKMonoidal : MonoidalCategory (hK A) where
  tensorObj X Y := Truncated.HomotopyCategory.mk (val X + val Y : A)
  whiskerLeft X _ _ f := eqToHom (by rw [eq_of_hom f])
  whiskerRight f Y := eqToHom (by rw [eq_of_hom f])
  tensorHom f g := eqToHom (by rw [eq_of_hom f, eq_of_hom g])
  tensorUnit := Truncated.HomotopyCategory.mk (0 : A)
  associator X Y Z := eqToIso (hK_ext (add_assoc (val X) (val Y) (val Z)))
  leftUnitor X := eqToIso (hK_ext (zero_add (val X)))
  rightUnitor X := eqToIso (hK_ext (add_zero (val X)))
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- Duals in `(K A, +)`: `a^∨ = -a`, evaluation and coevaluation the identity edges of `0`, with
`h(K A)` the discrete monoidal category of `A`. -/
def dualData : DualizabilityData (K A) (Kadd A) where
  unit := (0 : A)
  dual a := -(show A from a)
  ev _ := (0 : A)
  ev_src a := (neg_add_cancel (show A from a)).symm
  ev_tgt _ := rfl
  coev _ := (0 : A)
  coev_src _ := rfl
  coev_tgt a := (add_neg_cancel (show A from a)).symm
  contract a _ c := -(show A from a) + (show A from c)
  contract_src a b c := by
    show -(show A from a) + (show A from c) =
      -(show A from a) + (show A from b) + (-(show A from b) + (show A from c))
    abel
  contract_tgt _ _ _ := rfl
  monoidal := inferInstance
  tensorObj_mk _ _ := rfl
  tensorHom_edgeHoHom _ _ := Subsingleton.elim _ _
  tensorUnit_eq := rfl
  exactPairing a :=
    { coevaluation' := eqToHom (hK_ext (add_neg_cancel (show A from a)).symm)
      evaluation' := eqToHom (hK_ext (neg_add_cancel (show A from a)))
      coevaluation_evaluation' := Subsingleton.elim _ _
      evaluation_coevaluation' := Subsingleton.elim _ _ }
  coevaluation_eq _ := Subsingleton.elim _ _
  evaluation_eq _ := Subsingleton.elim _ _

end Duals

section Chain

open CartesianMonoidalCategory

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- The map of discrete simplicial sets of a homomorphism. -/
def Khom (φ : A →+ B) : K A ⟶ K B where
  app _ := TypeCat.ofHom φ

theorem Kadd_Khom (φ : A →+ B) : Kadd A ≫ Khom φ = (Khom φ ⊗ₘ Khom φ) ≫ Kadd B := by
  ext m p
  exact map_add φ (show A from p.1) (show A from p.2)

/-- The discrete quasicategory of a type. -/
abbrev qK (S : Type) : QCat.{0} := ⟨K S, inferInstance⟩

/-- `d₂ : ℤ → ℤ/2`, reduction mod 2. -/
abbrev d₂ : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)

/-- The cycles `Z₂ = ker d₂ = 2ℤ`. -/
abbrev Z₂ : AddSubgroup ℤ := d₂.ker

/-- `d₃ : ℤ → Z₂`, multiplication by 2. -/
def d₃ : ℤ →+ Z₂ :=
  (AddMonoidHom.mulLeft (2 : ℤ)).codRestrict Z₂ fun x => by
    rw [AddMonoidHom.mem_ker]
    show (((2 * x : ℤ)) : ZMod 2) = 0
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

theorem isPullback_Z₂ :
    IsPullback (Khom Z₂.subtype) (toUnit (K Z₂)) (Khom d₂) (SSet.const (0 : ZMod 2)) := by
  refine IsPullback.of_forall_isPullback_app fun m => ?_
  refine (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun x y h => Subtype.ext h.1, fun x _ hx => ?_⟩
  · ext x
    exact x.2
  · exact ⟨⟨x, (AddMonoidHom.mem_ker).2 hx⟩, rfl, rfl⟩

/-- Maps into the discrete point are equal. -/
theorem K_punit_ext {X : SSet.{0}} (f g : X ⟶ K PUnit) : f = g := by
  ext m x
  rfl

theorem isPullback_Z₁ :
    IsPullback (𝟙 (K (ZMod 2))) (toUnit (K (ZMod 2))) (Khom (0 : ZMod 2 →+ PUnit))
      (SSet.const PUnit.unit) := by
  have : IsIso (SSet.const (X := 𝟙_ SSet) (Y := K PUnit) PUnit.unit) :=
    ⟨⟨toUnit _, toUnit_unique _ _, K_punit_ext _ _⟩⟩
  exact IsPullback.of_horiz_isIso ⟨K_punit_ext _ _⟩

/-- `Z₀ ≃ ∗`. -/
theorem trivialFibration_punit : trivialFibrations (toUnit (K PUnit)) := by
  intro _ _ i _
  exact ⟨fun {f} {g} sq => ⟨⟨{
    l := SSet.const PUnit.unit
    fac_left := K_punit_ext _ _
    fac_right := toUnit_unique _ _ }⟩⟩⟩

/-- The categorical chain complex of `ℤ --2--> ℤ --mod 2--> ℤ/2`: `C₁ = ℤ/2 → Z₀ = ∗`,
`C₂ = ℤ → Z₁ = ℤ/2`, `C₃ = ℤ → Z₂ = 2ℤ`, as discrete quasicategories. -/
def chain : CategoricalChainComplex.{0} 3 where
  total
    | 0 => qK (ZMod 2)
    | 1 => qK ℤ
    | 2 => qK ℤ
  base
    | 0 => qK PUnit
    | 1 => qK (ZMod 2)
    | 2 => qK Z₂
  proj
    | 0 => Khom 0
    | 1 => Khom d₂
    | 2 => Khom d₃
  isCocartesianFibration
    | 0 => isCocartesianFibration_K _
    | 1 => isCocartesianFibration_K _
    | 2 => isCocartesianFibration_K _
  base_zero _ := trivialFibration_punit
  unit
    | 0 => PUnit.unit
    | 1 => (0 : ZMod 2)
    | 2 => (0 : Z₂)
  fiberInclusion
    | 0, _ => 𝟙 _
    | 1, _ => Khom Z₂.subtype
    | _ + 2, h => absurd h (by omega)
  isFiber
    | 0, _ => isPullback_Z₁
    | 1, _ => isPullback_Z₂
    | _ + 2, h => absurd h (by omega)

end Chain

/-- `PointedDeloopingSequence`: the deloopings `BBℤ → BB(ℤ/2)` of reduction mod 2, pointed at
the object `∗` of `BBℤ`. -/
def pointedSeq : PointedDeloopingSequence.{0} 1 :=
  seq d₂

/- `SymmetricStructure` asks for a comparison of `BBℤ → BB(ℤ/2)` with the
deloopings of the Γ-objects `⟨l⟩ ↦ A^l` as simplicial spaces. That comparison is expected to exist,
but it has not been constructed; `gammaMap_under` only compares the underlying loops. -/

/-- `DualizabilityData`: the discrete symmetric monoidal quasicategory `(ℤ, +)`, every object
`a` dualizable with dual `-a`. -/
def inhabitant_DualizabilityData : DualizabilityData (K ℤ) (Kadd ℤ) :=
  dualData

end QT.Witnesses.AlgebraicTopology.TQFT.Extended.SkeletalSequence
