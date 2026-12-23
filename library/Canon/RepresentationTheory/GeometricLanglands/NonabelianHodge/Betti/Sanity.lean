import Canon.RepresentationTheory.GeometricLanglands.NonabelianHodge.Betti
import Mathlib.Topology.Covering.Basic

universe u v w

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace TopCat.LocalSystemOf

variable {C : Type u} [Category.{0} C] {T : TopCat.{0}} [LocallyConnectedSpace T]
  (Z : LocalSystemOf C T)

/-- The empty open is a product: there is no point at which to test the germ map.
Catalogue: rt-con-connection-local-system-given-local-triviality. -/
theorem isTrivialOn_bot : Z.IsTrivialOn ⊥ :=
  ⟨fun _ ht => by simp at ht⟩

/-- The identification of the fibre at `s` with itself is the identity.
Catalogue: rt-con-connection-local-system-given-local-triviality. -/
theorem connection_refl {V : Opens T} (hV : Z.IsTrivialOn V) {s : T} (hs : s ∈ V) :
    Z.connection hV hs hs = Iso.refl _ :=
  Iso.ext (by simp [connection])

/-- Integrability: the identifications compose, `∇(t, u) ∘ ∇(s, t) = ∇(s, u)`.
Catalogue: rt-con-connection-local-system-given-local-triviality. -/
theorem connection_trans {V : Opens T} (hV : Z.IsTrivialOn V) {s t w : T} (hs : s ∈ V)
    (ht : t ∈ V) (hw : w ∈ V) :
    Z.connection hV hs ht ≪≫ Z.connection hV ht hw = Z.connection hV hs hw :=
  Iso.ext (by simp [connection])

/-- Sections over the product open are horizontal: the identification carries the germ at `s`
of a section over `V` to its germ at `t`.
Catalogue: rt-con-connection-local-system-given-local-triviality. -/
theorem germ_comp_connection {V : Opens T} (hV : Z.IsTrivialOn V) {s t : T} (hs : s ∈ V)
    (ht : t ∈ V) : Z.germ V s hs ≫ (Z.connection hV hs ht).hom = Z.germ V t ht := by
  simp [connection]

/-- Gluing: over a product open `W` inside a product open `V`, the identification computed on
`W` is the one computed on `V`.
Catalogue: rt-con-connection-local-system-given-local-triviality. -/
theorem connection_eq_of_le {V W : Opens T} (hV : Z.IsTrivialOn V) (hW : Z.IsTrivialOn W)
    (h : W ≤ V) {s t : T} (hs : s ∈ W) (ht : t ∈ W) :
    Z.connection hW hs ht = Z.connection hV (h hs) (h ht) := by
  have key : ∀ x (hx : x ∈ W), restrictAt Z.functor h ≫ Z.germ W x hx = Z.germ V x (h hx) :=
    fun x hx => NatTrans.ext (funext fun S => Presheaf.germ_res _ (homOfLE h) x hx)
  have := hW.isIso_germ s hs
  have := hW.isIso_germ t ht
  have := hV.isIso_germ s (h hs)
  have := hV.isIso_germ t (h ht)
  have : IsIso (restrictAt Z.functor h) := by
    have : IsIso (restrictAt Z.functor h ≫ Z.germ W s hs) := by rw [key]; infer_instance
    exact IsIso.of_isIso_comp_right _ (Z.germ W s hs)
  have hC : inv (Z.germ V s (h hs)) = inv (Z.germ W s hs) ≫ inv (restrictAt Z.functor h) :=
    IsIso.inv_eq_of_hom_inv_id (by rw [← key s hs]; simp)
  apply Iso.ext
  simp only [connection, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom]
  rw [hC, ← key t ht]
  simp

end TopCat.LocalSystemOf

namespace AlgebraicGeometry.RelativeBettiModuliStalk

section General

variable {C : Type u} [Category.{v} C] {X S : TopCat.{w}} {f : X ⟶ S} {s : S}
  {M : ConnectedComponents {z : X // f z = s} → C} [HasProduct M]

/-- An empty fibre has no components, and the stalk `M_B(X/S, n)_s` is the empty product, a
terminal object.
Catalogue: rt-con-extension-relative-betti-moduli-space-disconnected-fibers. -/
def isTerminalSpaceOfIsEmpty [IsEmpty {z : X // f z = s}] (Z : RelativeBettiModuliStalk f s M) :
    IsTerminal Z.space :=
  haveI : IsEmpty (ConnectedComponents {z : X // f z = s}) :=
    ConnectedComponents.isEmpty_iff_isEmpty.2 inferInstance
  haveI : IsEmpty (Discrete (ConnectedComponents {z : X // f z = s})) := ⟨fun d => isEmptyElim d.as⟩
  (isLimitEquivIsTerminalOfIsEmpty (c := limit.cone (Discrete.functor M))) (limit.isLimit _)

/-- Over a covering map the monodromy permutation is unique: lifts of a loop starting at the
inclusion of the fibre are unique, so any two structures have the same `perm`.
Catalogue: rt-con-extension-relative-betti-moduli-space-disconnected-fibers. -/
theorem perm_eq_of_isCoveringMap (hf : IsCoveringMap f) (Z Z' : RelativeBettiModuliStalk f s M) :
    Z.perm = Z'.perm := by
  refine MonoidHom.ext fun γ => Equiv.ext fun i => ?_
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe i
  induction γ using Path.Homotopic.Quotient.ind with
  | mk γ =>
  obtain ⟨Φ, h, hΦ, h0, h1, hp⟩ := Z.perm_isTransport γ
  obtain ⟨Φ', h', hΦ', h0', h1', hp'⟩ := Z'.perm_isTransport γ
  have key : (fun t => Φ (t, z)) = fun t => Φ' (t, z) :=
    hf.eq_of_comp_eq (Φ.continuous.comp (Continuous.prodMk_left z))
      (Φ'.continuous.comp (Continuous.prodMk_left z))
      (funext fun t => (hΦ t z).trans (hΦ' t z).symm) 0 ((h0 z).trans (h0' z).symm)
  have hz : h z = h' z := Subtype.ext ((h1 z).trans ((congrFun key 1).trans (h1' z).symm))
  exact (hp z).trans ((congrArg ConnectedComponents.mk hz).trans (hp' z).symm)

end General

section Types

variable {X S : TopCat.{w}} {f : X ⟶ S} {s : S}
  {M : ConnectedComponents {z : X // f z = s} → Type w} [∀ i, Nontrivial (M i)]

/-- The action determines the permutation: when every factor has two distinct points, a loop
acting trivially on `∏ᵢ M i` permutes no components.
Catalogue: rt-con-extension-relative-betti-moduli-space-disconnected-fibers. -/
theorem perm_eq_one_of_action_eq_one (Z : RelativeBettiModuliStalk f s M)
    {γ : FundamentalGroup S s} (hγ : Z.action γ = 1) : Z.perm γ = 1 := by
  classical
  refine Equiv.ext fun i => ?_
  by_contra hne
  rw [Equiv.Perm.one_apply] at hne
  obtain ⟨e, he⟩ := Z.action_permutes γ i
  have h1 : (Z.action γ).hom = 𝟙 _ := by rw [hγ]; rfl
  rw [h1, Category.id_comp] at he
  obtain ⟨a, b, hab⟩ := exists_pair_ne (M (Z.perm γ i))
  let c : ∀ l, M l := fun l => Classical.arbitrary _
  have hπ : ∀ g : ∀ l, M l, ∀ l, Pi.π M l ((Types.productIso M).inv g) = g l := fun g l =>
    (Types.productIso_inv_comp_π_apply M l g).trans rfl
  have hv : ∀ v : M (Z.perm γ i), v = e.hom (c i) := fun v => by
    have := ConcreteCategory.congr_hom he
      ((Types.productIso M).inv (Function.update c (Z.perm γ i) v))
    simpa only [types_comp_apply, hπ, Function.update_self,
      Function.update_of_ne (Ne.symm hne)] using this
  exact hab ((hv a).trans (hv b).symm)

end Types

section Product

/-- The product family `S × F → S`.
Catalogue: rt-con-extension-relative-betti-moduli-space-disconnected-fibers. -/
def prodFst (S F : TopCat.{u}) : TopCat.of (S × F) ⟶ S :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

variable {C : Type u} [Category.{v} C] {S F : TopCat.{u}} {s : S}
  {M : ConnectedComponents {z : TopCat.of (S × F) // prodFst S F z = s} → C} [HasProduct M]

/-- Over a product family `S × F → S` monodromy permutes no components: the permutation is trivial.
Catalogue: rt-con-extension-relative-betti-moduli-space-disconnected-fibers. -/
theorem perm_eq_one_of_prod (Z : RelativeBettiModuliStalk (prodFst S F) s M) : Z.perm = 1 := by
  refine MonoidHom.ext fun γ => Equiv.ext fun i => ?_
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe i
  induction γ using Path.Homotopic.Quotient.ind with
  | mk γ =>
  obtain ⟨Φ, h, _, h0, h1, hp⟩ := Z.perm_isTransport γ
  refine (hp z).trans ?_
  rw [MonoidHom.one_apply, Equiv.Perm.one_apply, ConnectedComponents.coe_eq_coe']
  apply pathComponent_subset_component
  refine ⟨{
    toFun := fun t => ⟨(s, (Φ (t, z)).2), rfl⟩
    continuous_toFun := ?_
    source' := ?_
    target' := ?_ }⟩
  · exact (continuous_const.prodMk (continuous_snd.comp
      (Φ.continuous.comp (Continuous.prodMk_left z)))).subtype_mk _
  · exact Subtype.ext (Prod.ext z.2.symm (by simp [h0]))
  · exact Subtype.ext (Prod.ext (h z).2.symm (by simp [h1]))

/-- Over a product family the trivial structure exists: trivial permutation, trivial action,
lift `Φ(t, z) = (γ(t), z)`.
Catalogue: rt-con-extension-relative-betti-moduli-space-disconnected-fibers. -/
theorem nonempty_of_prod : Nonempty (RelativeBettiModuliStalk (prodFst S F) s M) :=
  ⟨{ perm := 1
     perm_isTransport := fun γ =>
       ⟨⟨fun p => (γ p.1, (p.2.1 : S × F).2), by fun_prop⟩, id, fun _ _ => rfl,
        fun z => Prod.ext (γ.source.trans z.2.symm) rfl,
        fun z => Prod.ext (z.2.trans γ.target.symm) rfl, fun _ => rfl⟩
     action := 1
     action_permutes := fun _ _ => ⟨Iso.refl _, by
       change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
       simp⟩ }⟩

end Product

end AlgebraicGeometry.RelativeBettiModuliStalk

namespace AlgebraicGeometry.RelativeBettiModuliStalkGL

open Space

variable {k : CommRingCat.{u}} {X S : TopCat.{u}} {f : X ⟶ S} {s : S} {n : ℕ}

/-- Connected fibre: when `X_s` is connected (its one component is that of `x`), the stalk is the
connected-fibre relative Betti moduli space `Space.RelativeBettiModuliSpace f s x e`. The
permutation is trivial, and on the one factor `M_B(X_s, n) → Spec k` the inverse action of `γ` is
`Spec` of the `k`-algebra automorphism by which `γ` acts on the coordinate ring `inv_G R`.
Catalogue: rt-con-extension-relative-betti-moduli-space-disconnected-fibers. -/
theorem perm_eq_one_and_action_of_connected (x : {z : X // f z = s})
    (hx : ∀ i, ConnectedComponents.mk x = i) {R : CommAlgCat.{u} k}
    (e : (representations (FundamentalGroup {z : X // f z = s} x)
      (generalLinear (k := k) n)).CorepresentableBy R)
    [Finite (ConnectedComponents {z : X // f z = s})]
    (Z : RelativeBettiModuliStalkGL f s n (fun _ => x) hx (fun _ => e))
    (W : RelativeBettiModuliSpace f s x e) :
    Z.perm = 1 ∧ ∀ γ, ((Z.action γ).inv ≫ Pi.π _ (ConnectedComponents.mk x)).left =
      (Pi.π (fun _ => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (conjInvariants e)))))
        (Z.perm γ (ConnectedComponents.mk x))).left ≫
        Spec.map (CommRingCat.ofHom (W.action γ).toAlgHom.toRingHom) := by
  refine ⟨MonoidHom.ext fun γ => Equiv.ext fun i => (hx _).symm.trans (hx _), fun γ => ?_⟩
  induction γ using Path.Homotopic.Quotient.ind with
  | mk γ =>
  obtain ⟨Φ, h, c, ψ, hΦ, h0, h1, hψ, hmk⟩ := W.monodromy.isTransport γ
  obtain ⟨θ, hθ, hθφ⟩ := Z.action_transport γ Φ h hΦ h0 h1 (ConnectedComponents.mk x) c.symm
  have hθW : θ = (W.action (FundamentalGroup.fromPath (.mk γ))).toAlgHom :=
    AlgHom.ext fun g => Subtype.ext <| by
      have h1 := hθφ g R (𝟙 R)
      have h2 := W.action_spec _ ψ hmk g R (𝟙 R)
      have hψ' : ψ.toMonoidHom = (FundamentalGroup.fundamentalGroupMulEquivOfPath
          c.symm).toMonoidHom.comp (FundamentalGroup.map h x) := MonoidHom.ext hψ
      rw [← hψ'] at h1
      simpa using h1.trans h2.symm
  rw [hθW] at hθ
  exact hθ

/-- For a trivial group `Γ`, a corepresenting algebra `R` of `Hom(Γ, G)` is `k`: every
point of `Spec R` is the trivial representation, all of `R` is invariant, and `k → inv_G R` is
bijective.
Catalogue: rt-con-extension-relative-betti-moduli-space-disconnected-fibers. -/
theorem bijective_algebraMap_of_subsingleton {Γ : Type u} [Group Γ] [Subsingleton Γ]
    {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {R : CommAlgCat.{u} k}
    (e : (representations Γ G).CorepresentableBy R) :
    Function.Bijective (algebraMap k (conjInvariants e)) := by
  have hΓ : ∀ (A : CommAlgCat.{u} k) (a b : Γ →* G.obj A), a = b := fun _ a b =>
    MonoidHom.ext fun γ => by rw [Subsingleton.elim γ 1, map_one, map_one]
  have hsub : ∀ {A : CommAlgCat.{u} k} (φ ψ : R ⟶ A), φ = ψ := fun {A} φ ψ =>
    e.homEquiv.injective (hΓ A _ _)
  let ε : R ⟶ CommAlgCat.of k k := e.homEquiv.symm (1 : Γ →* G.obj (CommAlgCat.of k k))
  have hι : ∀ r : R, algebraMap k R (ε.hom r) = r := fun r =>
    congrArg (fun φ : R ⟶ R => φ.hom r) (hsub (ε ≫ CommAlgCat.ofHom (Algebra.ofId k R)) (𝟙 R))
  have hmem : ∀ r : R, r ∈ conjInvariants e := fun r =>
    Algebra.mem_iInf.2 fun _ => Algebra.mem_iInf.2 fun _ => Algebra.mem_iInf.2 fun _ =>
      congrArg (fun φ : R ⟶ _ => φ.hom r) (hsub _ _)
  refine ⟨fun a b hab => ?_, fun g => ⟨ε.hom g.1, Subtype.ext (hι g.1)⟩⟩
  simpa using congrArg (fun g : conjInvariants e => ε.hom g.1) hab

/-- An object `Y → B` of `Over B` whose structure map is an isomorphism is terminal.
Catalogue: rt-con-extension-relative-betti-moduli-space-disconnected-fibers. -/
def isTerminalOverMkOfIsIso {C : Type*} [Category C] {B Y : C} (g : Y ⟶ B) [IsIso g] :
    IsTerminal (Over.mk g) :=
  IsTerminal.ofUniqueHom (fun W => Over.homMk (W.hom ≫ inv g)) fun W m =>
    Over.OverMorphism.ext (by simpa using Over.w m)

/-- The base of the product: when every component `X_i` of the fibre is simply connected, every
factor `M_B(X_i, n) = Spec (inv R_i)` is `Spec k`, and the stalk `∏ᵢ M_B(X_i, n)`, a product of
`k`-schemes (fibre product over `Spec k`), is terminal among `k`-schemes, i.e. it is `Spec k`. An
absolute product over `Spec ℤ` fails this: two components give `Spec (k ⊗_ℤ k)`.
Catalogue: rt-con-extension-relative-betti-moduli-space-disconnected-fibers. -/
def isTerminalSpaceOfSubsingleton
    {x : ConnectedComponents {z : X // f z = s} → {z : X // f z = s}}
    {hx : ∀ i, ConnectedComponents.mk (x i) = i}
    {R : ConnectedComponents {z : X // f z = s} → CommAlgCat.{u} k}
    {e : ∀ i, (representations (FundamentalGroup {z : X // f z = s} (x i))
      (generalLinear (k := k) n)).CorepresentableBy (R i)}
    [Finite (ConnectedComponents {z : X // f z = s})]
    [∀ i, Subsingleton (FundamentalGroup {z : X // f z = s} (x i))]
    (Z : RelativeBettiModuliStalkGL f s n x hx e) : IsTerminal Z.space :=
  have hfac : ∀ i, IsTerminal
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (conjInvariants (e i)))))) := fun i =>
    haveI : IsIso (CommRingCat.ofHom (algebraMap k (conjInvariants (e i)))) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (bijective_algebraMap_of_subsingleton (e i))
    isTerminalOverMkOfIsIso _
  IsTerminal.ofUniqueHom (fun Y => Pi.lift fun i => (hfac i).from Y) fun _ _ =>
    Pi.hom_ext _ _ fun i => (hfac i).hom_ext _ _

/-- The map from the empty space to the point.
Catalogue: rt-con-extension-relative-betti-moduli-space-disconnected-fibers. -/
def emptyToPoint : TopCat.of PEmpty.{1} ⟶ TopCat.of PUnit.{1} :=
  TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

instance isEmpty_emptyFibre : IsEmpty {z : TopCat.of PEmpty.{1} // emptyToPoint z = PUnit.unit} :=
  ⟨fun z => z.1.elim⟩

instance isEmpty_components_emptyFibre :
    IsEmpty (ConnectedComponents {z : TopCat.of PEmpty.{1} // emptyToPoint z = PUnit.unit}) :=
  ConnectedComponents.isEmpty_iff_isEmpty.2 inferInstance

/-- Degenerate instance: the stalk of `M_B(X/S, 1)` over `k = ℤ` for the empty space over the
point. The fibre has no components, so there are no factors, no base points and no
corepresentations; the permutation and the action are trivial, and `action_transport` is vacuous.
It shows that the fields are jointly satisfiable and nothing more.
Catalogue: rt-con-extension-relative-betti-moduli-space-disconnected-fibers. -/
def emptyFibreStalkGL :
    RelativeBettiModuliStalkGL (k := .of ℤ) emptyToPoint PUnit.unit 1 (fun i => isEmptyElim i)
      (fun i => isEmptyElim i) (R := fun i => isEmptyElim i) (fun i => isEmptyElim i) where
  perm := 1
  perm_isTransport _ :=
    ⟨⟨fun p => isEmptyElim p.2, ⟨fun _ _ => by
        rw [Set.eq_empty_of_isEmpty (_ ⁻¹' _)]; exact isOpen_empty⟩⟩,
      id, fun _ z => isEmptyElim z, fun z => isEmptyElim z, fun z => isEmptyElim z,
      fun z => isEmptyElim z⟩
  action := 1
  action_permutes _ i := isEmptyElim i
  action_transport _ _ _ _ _ _ i := isEmptyElim i

end AlgebraicGeometry.RelativeBettiModuliStalkGL

