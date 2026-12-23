import Canon.Topology.MappingClassGroup.Presentation
import Canon.Topology.MappingClassGroup.QuantumRepresentation.QuotientMonodromy

open CategoryTheory MonoidalCategory

universe u v w u' v'

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace MonoidalCategory

/-- `listTensorCap [X₁, …, Xₙ] E = X₁ ⊗ (X₂ ⊗ ⋯ ⊗ (Xₙ ⊗ E))`; with `E = 𝟙` the source's
`X₁ ⊗ ⋯ ⊗ Xₙ`.
See more: lyubashenko-invariants-mcg, §6.5, unnumbered.
Catalogue: qt-con-z-g-n-and-the-operators-z-ak-z-bk-z-dk-z-ek-z-i-z-ri-z-sk. -/
def listTensorCap : List C → C → C
  | [], E => E
  | X :: L, E => X ⊗ listTensorCap L E

/-- `f^⊗g = listTensorCap [f, …, f] 𝟙` (`g` factors).
See more: lyubashenko-invariants-mcg, §6.5, unnumbered.
Catalogue: qt-con-z-g-n-and-the-operators-z-ak-z-bk-z-dk-z-ek-z-i-z-ri-z-sk. -/
abbrev listTensorPow (f : C) (g : ℕ) : C := listTensorCap (List.replicate g f) (𝟙_ C)

/-- `X₁ ⊗ ⋯ ⊗ Xᵢ ⊗ φ`: a morphism on the factors after `L` whiskered by the factors of `L`.
See more: lyubashenko-invariants-mcg, §6.2, unnumbered.
Catalogue: qt-con-representation-of-m0-n-on-hom-x1-xn-i-by-braidings-and-twist. -/
def listTensorWhisker {A B : List C} {E : C} : (L : List C) →
    (listTensorCap A E ⟶ listTensorCap B E) → (listTensorCap (L ++ A) E ⟶ listTensorCap (L ++ B) E)
  | [], φ => φ
  | X :: L, φ => X ◁ listTensorWhisker L φ

/-- `X₁ ⊗ ⋯ ⊗ Xₙ ≅ (X₁ ⊗ ⋯ ⊗ Xⱼ) ⊗ (Xⱼ₊₁ ⊗ ⋯ ⊗ Xₙ)`, by associators and unitors.
See more: lyubashenko-invariants-mcg, §6.3, unnumbered.
Catalogue: qt-con-representation-of-m1-n-on-hom-x1-xn-f. -/
def listTensorSplit : (L₁ L₂ : List C) →
    listTensorCap (L₁ ++ L₂) (𝟙_ C) ≅ listTensorCap L₁ (𝟙_ C) ⊗ listTensorCap L₂ (𝟙_ C)
  | [], _ => (λ_ _).symm
  | X :: L₁, L₂ => whiskerLeftIso X (listTensorSplit L₁ L₂) ≪≫ (α_ _ _ _).symm

/-- `(Y₁ ⊗ ⋯ ⊗ Yₘ) ⊗ E ≅ Y₁ ⊗ ⋯ ⊗ Yₘ ⊗ E`, by associators and unitors.
See more: lyubashenko-invariants-mcg, §6, unnumbered, p. 51.
Catalogue: qt-con-the-operator-z-t-j-k-representing-a-generator-of-mg-n-on-hom. -/
def listTensorTail : (L : List C) → (E : C) → listTensorCap L (𝟙_ C) ⊗ E ≅ listTensorCap L E
  | [], E => λ_ E
  | X :: L, E => α_ _ _ _ ≪≫ whiskerLeftIso X (listTensorTail L E)

end MonoidalCategory

namespace MappingClassRep

/-- `f^⊗(g-m) ⊗ φₘ` on `f^⊗g ⊗ E`: whisker by `f` until `m` factors of `f` remain, then apply `φ`.
See more: lyubashenko-invariants-mcg, §6.4.1, unnumbered.
Catalogue: qt-con-z-g-1-and-the-operators-z-ak-z-bk-z-dk-z-ek. -/
def replicateTail (f E : C) (m : ℕ)
    (φ : ∀ n, listTensorCap (List.replicate n f) E ⟶ listTensorCap (List.replicate n f) E) :
    (g : ℕ) → (listTensorCap (List.replicate g f) E ⟶ listTensorCap (List.replicate g f) E)
  | 0 => φ 0
  | g + 1 => if g + 1 ≤ m then φ (g + 1) else f ◁ replicateTail f E m φ g

variable [BraidedCategory C] [BalancedCategory C] {f : C}

section Monodromy

variable [LeftRigidCategory C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {ι : C ⥤ D} [ι.Monoidal] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {π : F ⟶ ι.obj f}

/-- `z(a_k) = f^⊗(g-k-1) ⊗ (T ⊗ T · Ω) ⊗ f^⊗(k-1)` (`a_{k+1}` of §6.4.1) with the monodromy
`Ω = Ω_{f,f}`, in which only the inner strands of the two handles wind round each other;
`z(a₀) = z(d₀)`.
See more: lyubashenko-invariants-mcg, §6.4.1, unnumbered.
Catalogue: qt-con-z-g-1-and-the-operators-z-ak-z-bk-z-dk-z-ek. -/
def zA {Ω : f ⊗ f ≅ f ⊗ f} (_hΩ : ComplementaryLemmas.IsQuotientMonodromy ι i π Ω) (T : f ⟶ f) {g : ℕ}
    (k : Fin g) : listTensorPow f g ⟶ listTensorPow f g :=
  replicateTail f (𝟙_ C) (k + 1) (fun
    | 0 => 𝟙 _
    | 1 => T ▷ 𝟙_ C
    | n + 2 => (α_ f f _).inv ≫ (Ω.hom ≫ (T ⊗ₘ T)) ▷
        listTensorCap (List.replicate n f) (𝟙_ C) ≫ (α_ f f _).hom) g

/-- `z(e_k) = f^⊗(g-k-1) ⊗ (Ω^r_{f, f^⊗k ⊗ E} · T ⊗ ν_{f^⊗k ⊗ E})` on `f^⊗g ⊗ E` with the right
monodromies `Ω^r`, in which one strand of the handle winds round all that follows it; `E = 𝟙` gives
`z(e_k)`, `Z(e_k) = Hom(X, z(e_k))`; other `E` serve `Z(t_{j,k})`.
See more: lyubashenko-invariants-mcg, §6.4.1, unnumbered.
Catalogue: qt-con-z-g-1-and-the-operators-z-ak-z-bk-z-dk-z-ek. -/
def zE {Ω : ∀ X : C, f ⊗ X ≅ f ⊗ X}
    (_hΩ : ∀ X, ComplementaryLemmas.IsQuotientRightMonodromy ι i π X (Ω X)) (E : C) (T : f ⟶ f) {g : ℕ}
    (k : Fin g) : listTensorCap (List.replicate g f) E ⟶ listTensorCap (List.replicate g f) E :=
  replicateTail f E (k + 1) (fun
    | 0 => 𝟙 _
    | n + 1 => (T ⊗ₘ (BalancedCategory.twist (listTensorCap (List.replicate n f) E)).hom) ≫
        (Ω (listTensorCap (List.replicate n f) E)).hom) g

end Monodromy

/-- `z(b_k) = f^⊗(g-k-1) ⊗ S T S⁻¹ ⊗ f^⊗k`. `Z(b_k) = Hom(X, z(b_k))`.
See more: lyubashenko-invariants-mcg, §6.4.1, unnumbered.
Catalogue: qt-con-z-g-1-and-the-operators-z-ak-z-bk-z-dk-z-ek. -/
def zB (S : f ≅ f) (T : f ⟶ f) {g : ℕ} (k : Fin g) : listTensorPow f g ⟶ listTensorPow f g :=
  replicateTail f (𝟙_ C) (k + 1) (fun
    | 0 => 𝟙 _
    | n + 1 => (S.inv ≫ T ≫ S.hom) ▷ listTensorCap (List.replicate n f) (𝟙_ C)) g

/-- `z(d_k) = f^⊗(g-k-1) ⊗ T ⊗ f^⊗k`. `Z(d_k) = Hom(X, z(d_k))`.
See more: lyubashenko-invariants-mcg, §6.4.1, unnumbered.
Catalogue: qt-con-z-g-1-and-the-operators-z-ak-z-bk-z-dk-z-ek. -/
def zD (T : f ⟶ f) {g : ℕ} (k : Fin g) : listTensorPow f g ⟶ listTensorPow f g :=
  replicateTail f (𝟙_ C) (k + 1) (fun
    | 0 => 𝟙 _
    | n + 1 => T ▷ listTensorCap (List.replicate n f) (𝟙_ C)) g

/-- `Z(Σ_{g,0}) = Hom(𝟙, f^⊗g)` and `Z(x) = Hom(𝟙, z(x))` for `z(x)` one of `zA`, `zB`, `zD`, `zE`:
an alias of Mathlib's postcomposition `(coyoneda.obj (op 𝟙)).map z` on `Hom(𝟙, f^⊗g)`.
See more: lyubashenko-invariants-mcg, §6.4.2, unnumbered.
Catalogue: qt-con-z-g-0-and-the-operators-z-ak-z-bk-z-dk-z-ek-for-the-closed-s. -/
abbrev closedZ {g : ℕ} (z : listTensorPow f g ⟶ listTensorPow f g) (v : 𝟙_ C ⟶ listTensorPow f g) :
    𝟙_ C ⟶ listTensorPow f g :=
  (coyoneda.obj (Opposite.op (𝟙_ C))).map z v

/-- `z(S_k) = f^⊗(g-k-1) ⊗ S ⊗ f^⊗k`; on `Z(Σ_{g,n})` handles act by `Hom(X, z)`, holes by
`holeBraidOp`, `holeTwistOp`.
See more: lyubashenko-invariants-mcg, §6.5, unnumbered.
Catalogue: qt-con-z-g-n-and-the-operators-z-ak-z-bk-z-dk-z-ek-z-i-z-ri-z-sk. -/
def zS (S : f ≅ f) {g : ℕ} (k : Fin g) : listTensorPow f g ⟶ listTensorPow f g :=
  replicateTail f (𝟙_ C) (k + 1) (fun
    | 0 => 𝟙 _
    | n + 1 => S.hom ▷ listTensorCap (List.replicate n f) (𝟙_ C)) g

/-- `Z(ωᵢ) = Hom(1 ⊗ c_{Xᵢ₊₁,Xᵢ} ⊗ 1, P)`: from `Hom(… Xᵢ Xᵢ₊₁ …, P)` to `Hom(… Xᵢ₊₁ Xᵢ …, P)`.
See more: lyubashenko-invariants-mcg, §6.2, unnumbered.
Catalogue: qt-con-representation-of-m0-n-on-hom-x1-xn-i-by-braidings-and-twist. -/
def holeBraidOp (L₁ : List C) (X Y : C) (L₂ : List C) {P : C}
    (φ : listTensorCap (L₁ ++ X :: Y :: L₂) (𝟙_ C) ⟶ P) :
    listTensorCap (L₁ ++ Y :: X :: L₂) (𝟙_ C) ⟶ P :=
  listTensorWhisker (A := Y :: X :: L₂) (B := X :: Y :: L₂) L₁
    ((α_ Y X _).inv ≫ (β_ Y X).hom ▷ listTensorCap L₂ (𝟙_ C) ≫ (α_ X Y _).hom) ≫ φ

/-- `Z(Rᵢ) = Hom(1 ⊗ ν_{Xᵢ} ⊗ 1, P)`, `ν = θ`; with `P = 𝟙` this and `holeBraidOp` are `Z(Σ_{0,n})`.
See more: lyubashenko-invariants-mcg, §6.2, unnumbered.
Catalogue: qt-con-representation-of-m0-n-on-hom-x1-xn-i-by-braidings-and-twist. -/
def holeTwistOp (L₁ : List C) (X : C) (L₂ : List C) {P : C}
    (φ : listTensorCap (L₁ ++ X :: L₂) (𝟙_ C) ⟶ P) : listTensorCap (L₁ ++ X :: L₂) (𝟙_ C) ⟶ P :=
  listTensorWhisker (A := X :: L₂) (B := X :: L₂) L₁
    ((BalancedCategory.twist X).hom ▷ listTensorCap L₂ (𝟙_ C)) ≫ φ

variable [RigidCategory C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D] {ι : C ⥤ D}
  [ι.Monoidal] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {π : F ⟶ ι.obj f}
  {Ω : ∀ X : C, f ⊗ X ≅ f ⊗ X}

/-- `Z(aⱼ)` on `Hom(X₁ ⊗ ⋯ ⊗ Xₙ, f)` (`L₁ = X₁ … Xⱼ₋₁`, `L₂ = Xⱼ … Xₙ`): transpose
`W = Xⱼ ⊗ ⋯ ⊗ Xₙ` to `f ⊗ ∨W`, apply `(Ω^r_{f,∨W})⁻¹`, transpose back, precompose `ν_W⁻¹`.
`Z(S) = Hom(X, S)`, etc.  The source prints `ν_{Xⱼ}⁻¹` for `ν_W⁻¹`; the two agree for `j = n`, but
with several holes only `ν_W⁻¹` satisfies the relation `a₁ = 1` of the same page.
See more: lyubashenko-invariants-mcg, §6.3, unnumbered.
Catalogue: qt-con-representation-of-m1-n-on-hom-x1-xn-f. -/
def torusAOp (_hΩ : ∀ X, ComplementaryLemmas.IsQuotientRightMonodromy ι i π X (Ω X)) (L₁ L₂ : List C)
    (φ : listTensorCap (L₁ ++ L₂) (𝟙_ C) ⟶ f) : listTensorCap (L₁ ++ L₂) (𝟙_ C) ⟶ f :=
  (listTensorSplit L₁ L₂).hom ≫
    listTensorCap L₁ (𝟙_ C) ◁ (BalancedCategory.twist (listTensorCap L₂ (𝟙_ C))).inv ≫
    (tensorRightHomEquiv _ (listTensorCap L₂ (𝟙_ C)) (listTensorCap L₂ (𝟙_ C))ᘁ f).symm
      (tensorRightHomEquiv _ (listTensorCap L₂ (𝟙_ C)) (listTensorCap L₂ (𝟙_ C))ᘁ f
          ((listTensorSplit L₁ L₂).inv ≫ φ) ≫ (Ω (listTensorCap L₂ (𝟙_ C))ᘁ).inv)

/-- `Z(t_{j,k})` on `Hom(X₁ ⊗ ⋯ ⊗ Xₙ, f^⊗g)` (`L₁ = X₁ … Xⱼ`, `L₂ = Xⱼ₊₁ … Xₙ`): transpose `W = L₂`
to `f^⊗g ⊗ ∨W`, apply `f^⊗(g-k-1) ⊗ (Ω^r_{f, f^⊗k ⊗ ∨W} · T ⊗ ν_{f^⊗k ⊗ ∨W})`, transpose back.
See more: lyubashenko-invariants-mcg, §6, unnumbered, p. 51.
Catalogue: qt-con-the-operator-z-t-j-k-representing-a-generator-of-mg-n-on-hom. -/
def holeCycleOp (hΩ : ∀ X, ComplementaryLemmas.IsQuotientRightMonodromy ι i π X (Ω X)) (T : f ⟶ f)
    (L₁ L₂ : List C) {g : ℕ} (k : Fin g)
    (φ : listTensorCap (L₁ ++ L₂) (𝟙_ C) ⟶ listTensorPow f g) :
    listTensorCap (L₁ ++ L₂) (𝟙_ C) ⟶ listTensorPow f g :=
  (listTensorSplit L₁ L₂).hom ≫
    (tensorRightHomEquiv _ (listTensorCap L₂ (𝟙_ C)) (listTensorCap L₂ (𝟙_ C))ᘁ _).symm
      (tensorRightHomEquiv _ (listTensorCap L₂ (𝟙_ C)) (listTensorCap L₂ (𝟙_ C))ᘁ _
          ((listTensorSplit L₁ L₂).inv ≫ φ) ≫
        (listTensorTail _ _).hom ≫ zE hΩ (listTensorCap L₂ (𝟙_ C))ᘁ T k ≫
          (listTensorTail _ _).inv)

end MappingClassRep

/-- A projective representation of `G` (`M_{g,n}`, hole permutation `p`) on the spaces
`Hom(X₁ ⊗ ⋯ ⊗ Xₙ, Y)` with ambiguity the powers of `c` (the source's `λ`): `Z(h)` carries labels
`X` to `X ∘ p(h)⁻¹`, `Z(1) = c^m`, `Z(h h') = c^m Z(h) Z(h')`, with `m` depending on `h`, `h'` only.
See more: lyubashenko-invariants-mcg, §6.1, unnumbered.
Catalogue: qt-con-representation-operators-z-h-of-mg-n-on-hom-x1-xn-f-g. -/
structure MappingClassRep.ProjectiveHomRep (k : Type w) [Field k] [Preadditive C] [Linear k C]
    {G : Type*} [Group G] {n : ℕ} (p : G →* Equiv.Perm (Fin n)) (Y : C) (c : kˣ) where
  /-- `Z(h) : Hom(X₁ ⊗ ⋯ ⊗ Xₙ, Y) → Hom(X_{p(h)⁻¹(1)} ⊗ ⋯ ⊗ X_{p(h)⁻¹(n)}, Y)`. -/
  op : ∀ (h : G) (X X' : Fin n → C), X' = X ∘ (p h).symm →
    (listTensorCap (List.ofFn X) (𝟙_ C) ⟶ Y) →ₗ[k] (listTensorCap (List.ofFn X') (𝟙_ C) ⟶ Y)
  /-- `Z(1)` is a power of `c` times the identity. -/
  map_one : ∃ m : ℤ, ∀ X (e : X = X ∘ (p 1).symm), op 1 X X e = ((c ^ m : kˣ) : k) • LinearMap.id
  /-- `Z(h h') = c^m Z(h) Z(h')`, the exponent `m` depending on `h` and `h'` only. -/
  map_mul : ∀ h h' : G, ∃ m : ℤ, ∀ (X X' X'' : Fin n → C) (e' : X' = X ∘ (p h').symm)
    (e : X'' = X' ∘ (p h).symm) (e'' : X'' = X ∘ (p (h * h')).symm),
    op (h * h') X X'' e'' = ((c ^ m : kˣ) : k) • (op h X' X'' e ∘ₗ op h' X X' e')

end CategoryTheory
