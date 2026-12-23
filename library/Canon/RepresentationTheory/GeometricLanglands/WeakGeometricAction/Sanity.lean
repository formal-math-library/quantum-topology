import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.Basic
import Canon.RepresentationTheory.GeometricLanglands.WeakGeometricAction
import Mathlib.CategoryTheory.Category.GaloisConnection

universe w v₁ u₁ v u

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

namespace WeakGeometricActionSanity

/-- A weak homomorphism from a group to `Discrete ℤₘ₀` (`ℤₘ₀ = WithZero (Multiplicative ℤ)` under
multiplication) never takes the idempotent, non-invertible class `[0]`.
Catalogue: rt-def-weak-homomorphism-group-monoidal-category. -/
theorem weakHom_discrete_ne_zero (Γ : Type) [Group Γ]
    (ρ : MonoidalCategory.WeakHom Γ (Discrete (WithZero (Multiplicative ℤ)))) (γ : Γ) :
    (ρ γ : Skeleton (Discrete (WithZero (Multiplicative ℤ)))) ≠ toSkeleton (Discrete.mk 0) := by
  intro h
  obtain ⟨b, hb⟩ : ∃ b : Discrete (WithZero (Multiplicative ℤ)), toSkeleton b = (ρ γ).inv :=
    ⟨_, toSkeleton_fromSkeleton_obj _⟩
  have h₁ := (ρ γ).val_inv
  rw [h, ← hb, ← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq] at h₁
  have h₀ : (0 : WithZero (Multiplicative ℤ)) * b.as = 1 :=
    Discrete.eq_of_hom (toSkeleton_eq_toSkeleton_iff.mp h₁).some.hom
  rw [zero_mul] at h₀
  exact zero_ne_one h₀

/-- `g ↦ [g]`, `G →* Skeleton (Discrete G)`. -/
def discreteClass (G : Type) [Group G] : G →* Skeleton (Discrete G) where
  toFun g := toSkeleton (Discrete.mk g)
  map_one' := Skeleton.one_eq.symm
  map_mul' g h := Skeleton.toSkeleton_tensorObj (Discrete.mk g) (Discrete.mk h)

/-- For a group `G`, `g ↦ [g]` is a weak homomorphism `G → Discrete G`.
Catalogue: rt-def-weak-homomorphism-group-monoidal-category. -/
theorem exists_weakHom_discrete (G : Type) [Group G] :
    ∃ ρ : MonoidalCategory.WeakHom G (Discrete G),
      ∀ g, (ρ g : Skeleton (Discrete G)) = toSkeleton (Discrete.mk g) :=
  ⟨(discreteClass G).toHomUnits, fun _ => rfl⟩

/-- The toy sheaf formalism with fibres `Discrete M`. -/
abbrev toyFormalism (M : Type) [CommMonoid M] : SheafFormalism Type :=
  ComplementaryLemmas.formalismOfMonoid Type M

/-- The toy action `K_γ = φ γ` of a monoid homomorphism `φ : Γ →* M`. -/
def toyAction {M : Type} [CommMonoid M] {Γ : Type} [Group Γ] (φ : Γ →* M) {X S : Type}
    (f : X ⟶ S) : (toyFormalism M).WeakGeometricAction Γ f where
  kernel γ := Discrete.mk (φ γ)
  kernelOne := ⟨eqToIso (congrArg Discrete.mk (map_one φ))⟩
  kernelMul γ γ' := ⟨eqToIso (congrArg Discrete.mk (map_mul φ γ γ'))⟩

/-- The degenerate weak geometric action: the trivial group acting on the point over the point in
the toy formalism with fibres `Discrete PUnit` (not `D⁻(qCoh)`), `K_1 = 1 = O_Δ`. -/
def trivialAction :
    (toyFormalism PUnit).WeakGeometricAction PUnit.{1} (𝟙 (PUnit : Type)) :=
  toyAction 1 _

/-- The relational sheaf formalism on `Type`: `D(Z) = (Set Z)ᵒᵈ` (reverse inclusion),
`⊗ = ∩`, unit `univ`, `f^*` the preimage and `f_*` the image (right adjoint to the preimage in the
reversed order). Convolution is composition of relations and `O_Δ` is the diagonal relation. -/
abbrev relFormalism : SheafFormalism Type := ComplementaryLemmas.formalismOfRelations

/-- `Bool → pt`. -/
def boolToPt : Bool ⟶ PUnit.{1} := TypeCat.ofHom fun _ => PUnit.unit

/-- In the relational formalism, `O_Δ` for `Bool` over a point is the diagonal relation, not the
structure sheaf `univ` of `Bool ×_pt Bool`: `(true, false)` is off the diagonal.
Catalogue: rt-def-weak-geometric-action-group-x-s. -/
theorem diagonalSheaf_ne_unit :
    relFormalism.diagonalSheaf boolToPt ≠ relFormalism.unit (pullback boolToPt boolToPt) := by
  intro h
  let q := (Types.pullbackIsoPullback boolToPt boolToPt).inv ⟨(true, false), rfl⟩
  have hq : q ∈ (⇑(pullback.diagonal boolToPt)) '' Set.univ :=
    Eq.mpr (congrArg (fun s : (Set (pullback boolToPt boolToPt))ᵒᵈ => q ∈ OrderDual.ofDual s) h)
      (Set.mem_univ q)
  obtain ⟨x, -, hx⟩ := hq
  have d₁ := ConcreteCategory.congr_hom (pullback.diagonal_fst boolToPt) x
  have d₂ := ConcreteCategory.congr_hom (pullback.diagonal_snd boolToPt) x
  have h₁ := congrArg (⇑(pullback.fst boolToPt boolToPt)) hx
  have h₂ := congrArg (⇑(pullback.snd boolToPt boolToPt)) hx
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at d₁ d₂
  simp [q, d₁, d₂] at h₁ h₂
  simp_all

/-- The kernels of a weak geometric action are invertible: `K_γ * K_{γ⁻¹} ≅ O_Δ ≅ K_{γ⁻¹} * K_γ`.
Catalogue: rt-def-weak-geometric-action-group-x-s. -/
theorem kernel_conv_inv {C : Type u} [Category.{v} C] [HasPullbacks C]
    {F : SheafFormalism.{v, u, v₁, u₁} C} {Γ : Type} [Group Γ] {X S : C} {f : X ⟶ S}
    (ρ : F.WeakGeometricAction Γ f) (γ : Γ) :
    Nonempty (((F.convolution f).obj (ρ.kernel γ)).obj (ρ.kernel γ⁻¹) ≅ F.diagonalSheaf f) ∧
      Nonempty (((F.convolution f).obj (ρ.kernel γ⁻¹)).obj (ρ.kernel γ) ≅ F.diagonalSheaf f) := by
  obtain ⟨e₁⟩ := ρ.kernelOne
  have h := ρ.kernelMul γ γ⁻¹
  have h' := ρ.kernelMul γ⁻¹ γ
  rw [mul_inv_cancel] at h
  rw [inv_mul_cancel] at h'
  exact ⟨⟨h.some.symm ≪≫ e₁⟩, ⟨h'.some.symm ≪≫ e₁⟩⟩

/-- The graph `{(x, y) | x = g y}` of a permutation of `X`, as a relation on `X`. -/
def permGraph {X : Type} (f : X ⟶ PUnit.{1}) (g : Equiv.Perm X) : relFormalism.D (pullback f f) :=
  OrderDual.toDual {q | pullback.fst f f q = g (pullback.snd f f q)}

/-- In the relational formalism the permutations of a set `X` act on `X` over a point through their
graphs: `K_{gh} = K_g * K_h` in this order.
Catalogue: rt-def-weak-geometric-action-group-x-s. -/
theorem exists_action_perm {X : Type} (f : X ⟶ PUnit.{1}) :
    ∃ ρ : relFormalism.WeakGeometricAction (Equiv.Perm X) f, ∀ g, ρ.kernel g = permGraph f g := by
  have hd (x : X) : pullback.fst f f (pullback.diagonal f x) = x :=
    ConcreteCategory.congr_hom (pullback.diagonal_fst f) x
  have hd' (x : X) : pullback.snd f f (pullback.diagonal f x) = x :=
    ConcreteCategory.congr_hom (pullback.diagonal_snd f) x
  let p := pullback.fst (pullback.snd f f) (pullback.fst f f)
  let r := pullback.snd (pullback.snd f f) (pullback.fst f f)
  have hp (t) : pullback.fst f f (SheafFormalism.pr₁₃ f t) = pullback.fst f f (p t) :=
    ConcreteCategory.congr_hom (pullback.lift_fst (p ≫ pullback.fst f f) (r ≫ pullback.snd f f) _) t
  have hr (t) : pullback.snd f f (SheafFormalism.pr₁₃ f t) = pullback.snd f f (r t) :=
    ConcreteCategory.congr_hom (pullback.lift_snd (p ≫ pullback.fst f f) (r ≫ pullback.snd f f) _) t
  have hc (t) : pullback.snd f f (p t) = pullback.fst f f (r t) :=
    ConcreteCategory.congr_hom (pullback.condition (f := pullback.snd f f)) t
  have h₁ : permGraph f 1 = relFormalism.diagonalSheaf f := by
    refine congrArg OrderDual.toDual (Set.ext fun q => ⟨fun hq => ⟨pullback.fst f f q, trivial,
      Types.ext_of_isPullback (IsPullback.of_hasPullback f f) (hd _) ((hd' _).trans hq)⟩, ?_⟩)
    rintro ⟨x, -, rfl⟩
    exact (hd x).trans (hd' x).symm
  have h₂ (g h : Equiv.Perm X) : permGraph f (g * h) =
      ((relFormalism.convolution f).obj (permGraph f g)).obj (permGraph f h) := by
    refine congrArg OrderDual.toDual (Set.ext fun q => ⟨fun hq => ?_, ?_⟩)
    · obtain ⟨q₁, h₁, h₁'⟩ := Types.exists_of_isPullback (IsPullback.of_hasPullback f f)
        (pullback.fst f f q) (h (pullback.snd f f q)) rfl
      obtain ⟨q₂, h₂, h₂'⟩ := Types.exists_of_isPullback (IsPullback.of_hasPullback f f)
        (h (pullback.snd f f q)) (pullback.snd f f q) rfl
      obtain ⟨t, rfl, rfl⟩ := Types.exists_of_isPullback (IsPullback.of_hasPullback
        (pullback.snd f f) (pullback.fst f f)) q₁ q₂ (h₁'.trans h₂.symm)
      exact ⟨t, ⟨h₁.trans (hq.trans (congrArg g h₁'.symm)), h₂.trans (congrArg h h₂'.symm)⟩,
        Types.ext_of_isPullback (IsPullback.of_hasPullback f f) ((hp t).trans h₁)
          ((hr t).trans h₂')⟩
    · rintro ⟨t, ⟨h₁, h₂⟩, rfl⟩
      exact (hp t).trans (h₁.trans (congrArg g ((hc t).trans (h₂.trans (congrArg h (hr t).symm)))))
  exact ⟨⟨permGraph f, ⟨eqToIso h₁⟩, fun g h => ⟨eqToIso (h₂ g h)⟩⟩, fun _ => rfl⟩

/-- In the toy formalism for `(ℕ, ·)`, the idempotent `0` is not the kernel of the unit of any
weak geometric action of the trivial group (`K_1 ≅ O_Δ = 1` is forced).
Catalogue: rt-def-weak-geometric-action-group-x-s. -/
theorem not_exists_action_zero :
    ¬ ∃ ρ : (toyFormalism ℕ).WeakGeometricAction PUnit.{1} (𝟙 (PUnit : Type)),
      ρ.kernel 1 = Discrete.mk 0 := by
  rintro ⟨ρ, hρ⟩
  obtain ⟨e⟩ := ρ.kernelOne
  have h : Discrete.as (ρ.kernel 1) = 1 := Discrete.eq_of_hom e.hom
  rw [hρ] at h
  exact absurd h (by simp)

/-- `ℤˣ = {±1}` acting through its kernels `±1 ∈ (ℤ, ·)`. -/
abbrev signAction : (toyFormalism ℤ).WeakGeometricAction ℤˣ (𝟙 (PUnit : Type)) :=
  toyAction (Units.coeHom ℤ) _

/-- With `D^b(Coh) = {a ≠ 2}`, all kernels `±1` of the sign action are coherent, but the action is
not finite: `K_{-1} · (-2) = 2`.
Catalogue: rt-def-finite-weak-geometric-action. -/
theorem not_isFinite_sign_ne_two :
    (∀ γ, Discrete.as (signAction.kernel γ) ≠ 2) ∧
      ¬ signAction.IsFinite (fun _ a => Discrete.as a ≠ 2) := by
  refine ⟨fun γ => ?_, fun h => ?_⟩
  · show (γ : ℤ) ≠ 2
    rcases Int.units_eq_one_or γ with rfl | rfl <;> simp
  · exact (h (-1)).2 (Discrete.mk (-2)) (by simp) (show ((-1 : ℤˣ) : ℤ) * (-2) = 2 by simp)

/-- If `D^b(Coh)` is empty, no weak geometric action is finite (the kernels must be coherent).
Catalogue: rt-def-finite-weak-geometric-action. -/
theorem not_isFinite_false {C : Type u} [Category.{v} C] [HasPullbacks C]
    {F : SheafFormalism.{v, u, v₁, u₁} C} {Γ : Type} [Group Γ] {X S : C} {f : X ⟶ S}
    (ρ : F.WeakGeometricAction Γ f) : ¬ ρ.IsFinite (fun _ _ => False) :=
  fun h => (h 1).1

/-- With `D^b(Coh) = {a ≠ 0}`, the sign action is finite.
Catalogue: rt-def-finite-weak-geometric-action. -/
theorem isFinite_sign_ne_zero : signAction.IsFinite (fun _ a => Discrete.as a ≠ 0) := by
  intro γ
  refine ⟨?_, fun M hM => ?_⟩
  · show (γ : ℤ) ≠ 0
    exact γ.ne_zero
  · show (γ : ℤ) * Discrete.as M ≠ 0
    exact mul_ne_zero γ.ne_zero hM

section Bruhat

variable {S : Type u} [Category.{v} S] [CartesianMonoidalCategory S]
  (F : AbelianPullbackFormalism.{v₁, u₁} S) {X : S} [HasDerivedCategory.{w} (F.Mod X)]
  {W : Type*} {cell : W → S} (incl : ∀ w, cell w ⟶ X)

/-- With no strata, the Bruhat-constructible complexes are exactly the bounded ones.
Catalogue: rt-con-constructible-derived-category-perverse-sheaves-flag-variety. -/
theorem bruhatConstructible_iff_of_isEmpty [IsEmpty W] (K : DerivedCategory (F.Mod X)) :
    F.bruhatConstructible incl K ↔ DerivedCategory.TStructure.t.bounded K :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ w => isEmptyElim w⟩⟩

/-- Bruhat constructibility is invariant under isomorphism in the derived category.
Catalogue: rt-con-constructible-derived-category-perverse-sheaves-flag-variety. -/
theorem bruhatConstructible_of_iso {K K' : DerivedCategory (F.Mod X)} (e : K ≅ K')
    (h : F.bruhatConstructible incl K) : F.bruhatConstructible incl K' := by
  refine ⟨(DerivedCategory.TStructure.t.bounded).prop_of_iso e h.1, fun n w => ?_⟩
  obtain ⟨V, hV, ⟨i⟩⟩ := h.2 n w
  exact ⟨V, hV, ⟨(F.pull (incl w)).mapIso
    ((DerivedCategory.homologyFunctor _ n).mapIso e).symm ≪≫ i⟩⟩

/-- On the point `X = pt` with the single cell `𝟙 : pt ⟶ pt`, a complex is Bruhat-constructible
iff it is bounded and each cohomology object `H^n(K)` is noetherian (finite-dimensional).
Catalogue: rt-con-constructible-derived-category-perverse-sheaves-flag-variety. -/
theorem bruhatConstructible_unit_iff [HasDerivedCategory.{w} (F.Mod (𝟙_ S))]
    (K : DerivedCategory (F.Mod (𝟙_ S))) :
    F.bruhatConstructible (cell := fun _ : Unit => 𝟙_ S) (fun _ => 𝟙 (𝟙_ S)) K ↔
      DerivedCategory.TStructure.t.bounded K ∧
        ∀ n : ℤ, IsNoetherianObject ((DerivedCategory.homologyFunctor _ n).obj K) := by
  have ht : F.pull (CartesianMonoidalCategory.toUnit (𝟙_ S)) = F.pull (𝟙 (𝟙_ S)) :=
    congrArg (fun g => F.pull g) (CartesianMonoidalCategory.toUnit_unique _ _)
  refine and_congr_right fun _ => forall_congr' fun n => ⟨fun h => ?_, fun h _ => ?_⟩
  · obtain ⟨V, hV, ⟨i⟩⟩ := h ()
    have : IsNoetherianObject V := hV
    exact isNoetherianObject_of_mono (Y := V)
      (((F.pullId _).app _).symm ≪≫ i ≪≫ (eqToIso ht).app V ≪≫ (F.pullId _).app V).hom
  · exact ⟨_, h, ⟨(eqToIso ht).symm.app _⟩⟩

/-- If `K` and `K[1]` are both Bruhat-perverse, then `K = 0`.
Catalogue: rt-con-constructible-derived-category-perverse-sheaves-flag-variety. -/
theorem isZero_of_bruhatPerverse_shift (p : Triangulated.TStructure (DerivedCategory (F.Mod X)))
    {K : DerivedCategory (F.Mod X)} (hK : F.bruhatPerverse incl p K)
    (hK₁ : F.bruhatPerverse incl p (K⟦(1 : ℤ)⟧)) : IsZero K := by
  have h₁ : p.ge 1 K := (p.ge 1).prop_of_iso
    ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by norm_num)).app K)
    (p.ge_shift 0 (-1) 1 (by norm_num) _ hK₁.2.2)
  exact (IsZero.iff_id_eq_zero K).mpr (p.zero' (𝟙 K) hK.2.1 h₁)

end Bruhat

section Pro

variable {P : Type u} [Category.{v} P] {Λ : Type*} [AddCommGroup Λ]

/-- With trivial monodromy, a pro-object lies in `P̂` iff it is essentially constant, i.e. its
functor `Hom(M, −)` on `P` is corepresentable (`M` lies in `P`).
Catalogue: rt-def-pro-completed-categories-p-d-p-iw-d-iw. -/
theorem hasCoinvariantsIn_one_iff (M : (Ind Pᵒᵖ)ᵒᵖ) :
    Monodromy.HasCoinvariantsIn (1 : Multiplicative Λ →* Aut (𝟭 P)) M ↔
      ((Ind.inclusion Pᵒᵖ).obj M.unop).IsRepresentable := by
  set A := (Ind.inclusion Pᵒᵖ).obj M.unop
  have hact : ∀ (N : P) (l : Λ) (φ : A.obj (op (op N))),
      Monodromy.proAct (1 : Multiplicative Λ →* Aut (𝟭 P)) M N l φ = φ :=
    fun N _ φ => Functor.map_id_apply A _ φ
  constructor
  · rintro ⟨X, p, -, h⟩
    refine Functor.RepresentableBy.isRepresentable (Y := op X)
      { homEquiv := fun {Z} => Equiv.ofBijective (fun g : Z ⟶ op X => A.map g.op p) ⟨?_, ?_⟩
        homEquiv_comp := fun f g => ?_ }
    · intro g₁ g₂ hg
      exact Quiver.Hom.unop_inj ((h Z.unop (A.map g₁.op p) (fun l => hact _ l _)).unique
        (y₁ := g₁.unop) (y₂ := g₂.unop) rfl hg.symm)
    · intro φ
      obtain ⟨g, hg, -⟩ := h Z.unop φ (fun l => hact _ l _)
      exact ⟨g.op, hg⟩
    · change A.map (f ≫ g).op p = A.map f.op (A.map g.op p)
      rw [op_comp, Functor.map_comp]
      rfl
  · intro hA
    obtain ⟨Y, ⟨e⟩⟩ := hA.has_representation
    refine ⟨Y.unop, e.homEquiv (𝟙 Y), fun l => hact _ l _, fun N φ _ =>
      ⟨(e.homEquiv.symm φ).unop, ?_, fun g hg => ?_⟩⟩
    · change A.map (e.homEquiv.symm φ).op (e.homEquiv (𝟙 Y)) = φ
      rw [← e.homEquiv_eq, Equiv.apply_symm_apply]
    · apply Quiver.Hom.op_inj
      rw [Quiver.Hom.op_unop, Equiv.eq_symm_apply, e.homEquiv_eq]
      exact hg

/-- With trivial monodromy, every object of `P` (a constant pro-object) lies in `P̂`.
Catalogue: rt-def-pro-completed-categories-p-d-p-iw-d-iw. -/
theorem hasCoinvariantsIn_one_yoneda (X : P) :
    Monodromy.HasCoinvariantsIn (1 : Multiplicative Λ →* Aut (𝟭 P))
      (op (Ind.yoneda.obj (op X))) :=
  (hasCoinvariantsIn_one_iff _).mpr
    (Functor.IsRepresentable.mk' (Ind.yonedaCompInclusion.app (op X)).symm)

/-- On a constant pro-object `X`, the monodromy acts on `Hom(X, N)` by postcomposition with
`mon_λ(N)`, through Mathlib's identification of `Hom_{Pro(P)}(X, N)` with `Hom_P(X, N)`.
Catalogue: rt-def-pro-completed-categories-p-d-p-iw-d-iw. -/
theorem proAct_yoneda (mon : Multiplicative Λ →* Aut (𝟭 P)) (X N : P) (l : Λ) (g : X ⟶ N) :
    Monodromy.proAct mon (op (Ind.yoneda.obj (op X))) N l
        ((Ind.yonedaCompInclusion.app (op X)).inv.app (op (op N)) g.op) =
      (Ind.yonedaCompInclusion.app (op X)).inv.app (op (op N))
        (g ≫ (mon (Multiplicative.ofAdd l)).hom.app N).op :=
  (NatTrans.naturality_apply (Ind.yonedaCompInclusion.app (op X)).inv _ g.op).symm

/-- The sign automorphism `-𝟙` of the identity functor of a preadditive category. -/
def signAut (Q : Type u) [Category.{v} Q] [Preadditive Q] : Aut (𝟭 Q) where
  hom := -𝟙 _
  inv := -𝟙 _
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The sign monodromy of `ℤ` on `ModuleCat ℚ`, `n ↦ (-1)^n`. -/
def signMon : Multiplicative ℤ →* Aut (𝟭 (ModuleCat.{0} ℚ)) :=
  zpowersHom _ (signAut _)

open ZeroObject in
/-- With the sign monodromy on `ModuleCat ℚ`, every constant pro-object `X` lies in `P̂` with
coinvariants `X / 2X = 0`: the invariant maps `X ⟶ N` are exactly `0`, and they factor uniquely
through `0`. (With the invariance of the test maps dropped, the constant `ℚ` would be excluded.)
Catalogue: rt-def-pro-completed-categories-p-d-p-iw-d-iw. -/
theorem hasCoinvariantsIn_signMon_yoneda (X : ModuleCat.{0} ℚ) :
    Monodromy.HasCoinvariantsIn signMon (op (Ind.yoneda.obj (op X))) := by
  set e := Ind.yonedaCompInclusion.app (op X)
  have nat : ∀ (Y N : ModuleCat.{0} ℚ) (g : X ⟶ Y) (h : Y ⟶ N),
      ((Ind.inclusion _).obj (Ind.yoneda.obj (op X))).map h.op.op (e.inv.app (op (op Y)) g.op) =
        e.inv.app (op (op N)) (g ≫ h).op :=
    fun _ _ g h => (NatTrans.naturality_apply e.inv h.op.op g.op).symm
  refine ⟨0, e.inv.app _ (0 : X ⟶ 0).op, fun l => ?_, fun N φ hφ => ?_⟩
  · rw [proAct_yoneda, zero_comp]
  obtain ⟨g, rfl⟩ : ∃ g : X ⟶ N, e.inv.app (op (op N)) g.op = φ :=
    ⟨(e.hom.app _ φ).unop, by simp⟩
  have hg : g = 0 := by
    have h1 := hφ 1
    rw [proAct_yoneda] at h1
    have h2 : g ≫ (signMon (Multiplicative.ofAdd 1)).hom.app N = g :=
      Quiver.Hom.op_inj ((e.app (op (op N))).symm.toEquiv.injective h1)
    have hs : signMon (Multiplicative.ofAdd 1) = signAut _ := by
      rw [signMon, zpowersHom_apply, toAdd_ofAdd, zpow_one]
    have h3 : -g = g := by simpa [hs, signAut] using h2
    have h4 : (2 : ℚ) • g = 0 := by
      rw [two_smul]
      nth_rw 1 [← h3]
      exact neg_add_cancel g
    exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
  subst hg
  exact ⟨0, (nat 0 N 0 0).trans (by rw [zero_comp]), fun h _ => (isZero_zero _).eq_of_src _ _⟩

end Pro

end WeakGeometricActionSanity
