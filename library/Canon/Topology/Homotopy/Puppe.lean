import Canon.AlgebraicTopology.LoopSpace.Basic

universe u

open CategoryTheory unitInterval

namespace CategoryTheory.Functor

variable {C : Type*} [Category C] (T : C ⥤ C) {A₀ A₁ A₂ : C}

/-- The objects `A₀, A₁, A₂, TA₀, TA₁, TA₂, T²A₀, …` of a Puppe-type sequence.
See more: May, A concise course in algebraic topology, §4, unnumbered, prose (p. 59).
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (p. 61).
Catalogue: ht-con-cofiber-sequence-puppe-sequence,
ht-con-fiber-sequence-puppe-sequence-fiber-variant. -/
def puppeSequenceObj (A₀ A₁ A₂ : C) : ℕ → C
  | 0 => A₀ | 1 => A₁ | 2 => A₂ | n + 3 => T.obj (puppeSequenceObj A₀ A₁ A₂ n)

/-- The unsigned maps `a, b, c, Ta, Tb, Tc, T²a, …` of a Puppe-type sequence.
See more: May, A concise course in algebraic topology, §4, unnumbered, prose (p. 59).
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (p. 61).
Catalogue: ht-con-cofiber-sequence-puppe-sequence,
ht-con-fiber-sequence-puppe-sequence-fiber-variant. -/
def puppeSequenceMap (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (c : A₂ ⟶ T.obj A₀) :
    (n : ℕ) → T.puppeSequenceObj A₀ A₁ A₂ n ⟶ T.puppeSequenceObj A₀ A₁ A₂ (n + 1)
  | 0 => a | 1 => b | 2 => c | n + 3 => T.map (puppeSequenceMap a b c n)

/-- The sequence `A₀ → A₁ → A₂ → TA₀ → ⋯` whose `k`-th block is `(-1)ᵏ Tᵏ(a, b, c)`, the sign
`-Tg = Tg ≫ s` applied once to the outermost `T` in odd blocks.
See more: May, A concise course in algebraic topology, §4, unnumbered, prose (p. 59).
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (p. 61).
Catalogue: ht-con-cofiber-sequence-puppe-sequence,
ht-con-fiber-sequence-puppe-sequence-fiber-variant. -/
def puppeSequence (s : ∀ Z, T.obj Z ⟶ T.obj Z) (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂)
    (c : A₂ ⟶ T.obj A₀) : ℕ ⥤ C :=
  Functor.ofSequence (X := T.puppeSequenceObj A₀ A₁ A₂) fun
    | n + 3 => T.puppeSequenceMap a b c (n + 3) ≫
        if n / 3 % 2 = 0 then s (T.puppeSequenceObj A₀ A₁ A₂ (n + 1)) else 𝟙 _
    | n => T.puppeSequenceMap a b c n

end CategoryTheory.Functor

namespace PointedTopCat

variable {X Y : PointedTopCat.{u}}

/-- The based mapping path space of a based map `f : X → Y`: pairs `(x, p)` of a point `x` of
`X` and a path `p` in `Y` with `p 1 = f x`, based at `(x₀, const y₀)`; this is the unbased
`N f` with the path run backwards.
See more: May, A concise course in algebraic topology, §5, unnumbered, prose (p. 61).
Catalogue: ht-con-mapping-path-space-based-variant. -/
def basedMappingPathSpace (f : X ⟶ Y) : PointedTopCat.{u} :=
  have hf : f.right.hom X.pt = Y.pt := ConcreteCategory.congr_hom (Under.w f) PUnit.unit
  of {p : X.right × C(I, Y.right) // p.2 1 = f.right.hom p.1} ⟨(X.pt, .const I Y.pt), hf.symm⟩

/-- The flip `ΣZ → ΣZ`, `[z, t] ↦ [z, 1 - t]`; `Σg` followed by it is May's `-Σg`.
See more: May, A concise course in algebraic topology, §4, unnumbered, prose (p. 59).
Catalogue: ht-con-cofiber-sequence-puppe-sequence. -/
def suspensionFlip (Z : PointedTopCat.{u}) : suspension.obj Z ⟶ suspension.obj Z :=
  have h : ∀ p : Z.right × I, SuspensionCollapsed Z.pt p → SuspensionCollapsed Z.pt (p.1, σ p.2) :=
    fun p hp ↦ hp.imp id fun h ↦ h.symm.imp (fun h ↦ by simp only [h, symm_one])
      (fun h ↦ by simp only [h, symm_zero])
  Under.homMk (TopCat.ofHom ⟨Quot.map (Prod.map id σ) fun _ _ hpq ↦ ⟨h _ hpq.1, h _ hpq.2⟩,
      continuous_quot_map _ (continuous_id.prodMap continuous_symm)⟩)
    (by ext ⟨⟩; exact Quot.sound ⟨.inl rfl, .inl rfl⟩)

/-- The identifications making `Cf = (X × I ⊔ Y)/∼` the reduced mapping cone `Y ∪_f CX`.
See more: May, A concise course in algebraic topology, §4, unnumbered, prose (p. 59).
Catalogue: ht-con-cofiber-sequence-puppe-sequence. -/
inductive HomotopyCofiberRel (f : X ⟶ Y) : X.right × I ⊕ Y.right → X.right × I ⊕ Y.right → Prop
  /-- The base of the cone is glued along `f`: `(x, 0) ∼ f x`. -/
  | base (x : X.right) : HomotopyCofiberRel f (.inl (x, 0)) (.inr (f.right.hom x))
  /-- The apex of the cone is the basepoint: `(x, 1) ∼ ∗`. -/
  | apex (x : X.right) : HomotopyCofiberRel f (.inl (x, 1)) (.inr Y.pt)
  /-- The cone is reduced: `(x₀, t) ∼ ∗`. -/
  | basepoint (t : I) : HomotopyCofiberRel f (.inl (X.pt, t)) (.inr Y.pt)

/-- The homotopy cofiber `Cf = Y ∪_f CX`, `CX = X ∧ I` with `I` based at `1`, based at `∗ ∈ Y`.
See more: May, A concise course in algebraic topology, §4, unnumbered, prose (p. 59).
Catalogue: ht-con-cofiber-sequence-puppe-sequence. -/
def homotopyCofiber (f : X ⟶ Y) : PointedTopCat.{u} :=
  of (Quot (HomotopyCofiberRel f)) (Quot.mk _ (.inr Y.pt))

/-- The inclusion `i : Y → Cf`.
See more: May, A concise course in algebraic topology, §4, unnumbered, prose (p. 59).
Catalogue: ht-con-cofiber-sequence-puppe-sequence. -/
def homotopyCofiber.incl (f : X ⟶ Y) : Y ⟶ homotopyCofiber f :=
  Under.homMk (TopCat.ofHom ⟨(Quot.mk _ <| .inr ·), continuous_quot_mk.comp continuous_inr⟩) rfl

/-- The quotient `π : Cf → Cf/Y = ΣX`, `[x, t] ↦ [x, t]`, collapsing `Y`.
See more: May, A concise course in algebraic topology, §4, unnumbered, prose (p. 59).
Catalogue: ht-con-cofiber-sequence-puppe-sequence. -/
def homotopyCofiber.toSuspension (f : X ⟶ Y) : homotopyCofiber f ⟶ suspension.obj X :=
  Under.homMk (TopCat.ofHom ⟨Quot.lift (Sum.elim (Quot.mk _) fun _ ↦ Quot.mk _ (X.pt, 0)) <| by
      rintro _ _ (x | x | t) <;> exact Quot.sound
        ⟨by simp only [SuspensionCollapsed, true_or, or_true], .inl rfl⟩,
    continuous_quot_lift _ (continuous_quot_mk.sumElim continuous_const)⟩) (by ext ⟨⟩; rfl)

/-- The cofiber sequence `X → Y → Cf → ΣX → ΣY → ΣCf → Σ²X → ⋯` of `f`, with maps
`f, i, π, -Σf, -Σi, -Σπ, Σ²f, …`, where `(-Σf)[x, t] = [f x, 1 - t]`.
See more: May, A concise course in algebraic topology, §4, unnumbered, prose (p. 59).
Catalogue: ht-con-cofiber-sequence-puppe-sequence. -/
def cofiberSequence (f : X ⟶ Y) : ℕ ⥤ PointedTopCat.{u} :=
  suspension.puppeSequence suspensionFlip f (homotopyCofiber.incl f)
    (homotopyCofiber.toSuspension f)

/-- Loop reversal `ΩZ → ΩZ`, `ζ ↦ ζ(1 - ·)`; `Ωg` followed by it is May's `-Ωg`.
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (p. 61).
Catalogue: ht-con-fiber-sequence-puppe-sequence-fiber-variant. -/
def loopReverse (Z : PointedTopCat.{u}) : loop.obj Z ⟶ loop.obj Z :=
  Under.homMk (TopCat.ofHom ⟨Path.symm, Path.continuous_symm⟩) rfl

/-- The homotopy fiber `Ff = X ×_f PY = {(x, γ) | γ(0) = ∗, γ(1) = f x}`, based at
`(x₀, const y₀)`: the fiber of `Nf → Y`, `(x, χ) ↦ χ(0)`, over `∗`.
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (p. 61).
Catalogue: ht-con-fiber-sequence-puppe-sequence-fiber-variant. -/
def homotopyFiber (f : X ⟶ Y) : PointedTopCat.{u} :=
  have hf : f.right.hom X.pt = Y.pt := ConcreteCategory.congr_hom (Under.w f) PUnit.unit
  of {p : X.right × C(I, Y.right) // p.2 0 = Y.pt ∧ p.2 1 = f.right.hom p.1}
    ⟨(X.pt, .const I Y.pt), rfl, hf.symm⟩

/-- The inclusion `ι : ΩY → Ff`, `ι(χ) = (∗, χ)`.
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (p. 61).
Catalogue: ht-con-fiber-sequence-puppe-sequence-fiber-variant. -/
def homotopyFiber.incl (f : X ⟶ Y) : loop.obj Y ⟶ homotopyFiber f :=
  have hf : f.right.hom X.pt = Y.pt := ConcreteCategory.congr_hom (Under.w f) PUnit.unit
  Under.homMk (TopCat.ofHom ⟨fun χ : Path Y.pt Y.pt ↦ ⟨(X.pt, χ), χ.source, χ.target.trans hf.symm⟩,
    (continuous_const.prodMk continuous_induced_dom).subtype_mk _⟩) (by ext ⟨⟩; rfl)

/-- The projection `π : Ff → X`, `(x, γ) ↦ x`.
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (p. 61).
Catalogue: ht-con-fiber-sequence-puppe-sequence-fiber-variant. -/
def homotopyFiber.proj (f : X ⟶ Y) : homotopyFiber f ⟶ X :=
  Under.homMk (TopCat.ofHom ⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtype_val⟩) rfl

/-- The fiber sequence `⋯ → ΩFf → ΩX → ΩY → Ff → X → Y` of `f` (term `n` is the `n`-th from
the right), with maps `f, π, ι, -Ωf, -Ωπ, -Ωι, Ω²f, …`, where `(-Ωf)(ζ)(t) = f(ζ(1 - t))`.
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (p. 61).
Catalogue: ht-con-fiber-sequence-puppe-sequence-fiber-variant. -/
def fiberSequence (f : X ⟶ Y) : ℕᵒᵖ ⥤ PointedTopCat.{u} :=
  (loop.op.puppeSequence (fun Z ↦ (loopReverse Z.unop).op) f.op (homotopyFiber.proj f).op
    (homotopyFiber.incl f).op).leftOp

/-- The comparison `η : Ff → ΩCf`, `η(x, γ)(t) = γ(2t)` for `t ≤ 1/2` and `= [x, 2t - 1]` for
`t ≥ 1/2`: the path `γ` into `Y ⊂ Cf` followed by the cone line through `x`.
See more: May, A concise course in algebraic topology, §7, unnumbered, prose (p. 63).
Catalogue: ht-con-comparison-maps-ff-cf-and-ff-cf. -/
noncomputable def fiberToLoopCofiber (f : X ⟶ Y) : homotopyFiber f ⟶ loop.obj (homotopyCofiber f) :=
  let i := (homotopyCofiber.incl f).right.hom
  let γ₁ (z : (homotopyFiber f).right) : Path (i Y.pt) (i (f.right.hom z.1.1)) :=
    (⟨z.1.2, z.2.1, z.2.2⟩ : Path Y.pt _).map i.continuous
  let γ₂ (z : (homotopyFiber f).right) : Path (i (f.right.hom z.1.1)) (i Y.pt) :=
    ⟨⟨fun t ↦ Quot.mk _ (.inl (z.1.1, t)), continuous_quot_mk.comp
      (continuous_inl.comp (continuous_const.prodMk continuous_id))⟩,
      Quot.sound (.base _), Quot.sound (.apex _)⟩
  Under.homMk (TopCat.ofHom ⟨fun z ↦ (γ₁ z).trans (γ₂ z), Path.continuous_uncurry_iff.1 <|
    Path.trans_continuous_family γ₁ (i.continuous.comp <| continuous_eval.comp <|
      (continuous_snd.comp <| continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) γ₂
      (continuous_quot_mk.comp <| continuous_inl.comp <|
        (continuous_fst.comp <| continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩)
    (by ext ⟨⟩; exact Path.ext (funext fun t ↦ (Path.trans_apply _ _ t).trans
      (by split_ifs <;> first | rfl | exact Quot.sound (.basepoint _))))

/-- The comparison `ε : ΣFf → Cf`, `ε[(x, γ), t] = η(x, γ)(t)`, the adjoint of `η`.
See more: May, A concise course in algebraic topology, §7, unnumbered, prose (p. 63).
Catalogue: ht-con-comparison-maps-ff-cf-and-ff-cf. -/
noncomputable def suspensionFiberToCofiber (f : X ⟶ Y) :
    suspension.obj (homotopyFiber f) ⟶ homotopyCofiber f :=
  (suspensionLoopAdjunction.homEquiv _ _).symm (fiberToLoopCofiber f)

/-- The inclusion `i : (A, ∗) → (X, ∗)` of a subspace `A ⊂ X` containing the basepoint.
See more: May, A concise course in algebraic topology, §2, unnumbered (p. 65).
Catalogue: ht-con-fiber-sequence. -/
def subspaceIncl (X : PointedTopCat.{u}) (A : Set X.right) (hA : X.pt ∈ A) :
    of A ⟨X.pt, hA⟩ ⟶ X :=
  Under.homMk (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) rfl

/-- The fiber sequence `⋯ → ΩFi → ΩA → ΩX → Fi → A → X` of a pair `∗ ∈ A ⊂ X`: the fiber
sequence of the inclusion `i`, where `Fi ≅ P(X; ∗, A)` and `Fi → A` is the endpoint `p₁`.
See more: May, A concise course in algebraic topology, §2, unnumbered (p. 65).
Catalogue: ht-con-fiber-sequence. -/
def pairFiberSequence (X : PointedTopCat.{u}) (A : Set X.right) (hA : X.pt ∈ A) :
    ℕᵒᵖ ⥤ PointedTopCat.{u} :=
  fiberSequence (subspaceIncl X A hA)

end PointedTopCat
