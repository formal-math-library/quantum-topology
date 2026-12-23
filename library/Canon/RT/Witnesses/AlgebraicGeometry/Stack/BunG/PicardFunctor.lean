import Canon.AlgebraicGeometry.Stack.BunG.PicardFunctor
import Canon.AlgebraicGeometry.Stack.BunG.PicardFunctor.Sanity
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.SingleObj

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.Stack.BunG.PicardFunctor

/-- `μ₃`. -/
abbrev μ₃ := Multiplicative (ZMod 3)

/-- `μ₂`. -/
abbrev μ₂ := Multiplicative (ZMod 2)

/-- `μ₄`. -/
abbrev μ₄ := Multiplicative (ZMod 4)

/-- `Res_S : H¹(𝔾_m, μ₃) = μ₃ → μ₃^{0, ∞}`, `h ↦ (h, h⁻¹)` (residues at `0` and `∞`). -/
def resP1 : μ₃ →* (Fin 2 → μ₃) where
  toFun h := ![h, h⁻¹]
  map_one' := by ext i; fin_cases i <;> simp
  map_mul' a b := by ext i; fin_cases i <;> simp [mul_comm]

/-- `δ : (Π∨)^{0, ∞} → H¹_c(𝔾_m, Π∨) = Π∨`, `χ ↦ χ₀ / χ_∞`. -/
def coboundaryP1 : (Fin 2 → (μ₃ →* μ₃)) →* (μ₃ →* μ₃) where
  toFun χ := χ 0 * (χ 1)⁻¹
  map_one' := by simp
  map_mul' a b := by simp only [Pi.mul_apply, mul_inv]; exact mul_mul_mul_comm _ _ _ _

/-- The Poincaré pairing `(h, ψ)_P = ψ(h)⁻¹` on `H¹(𝔾_m, μ₃) × H¹_c(𝔾_m, Π∨)`. -/
def poincareP1 : μ₃ →* (μ₃ →* μ₃) →* μ₃ where
  toFun h :=
    { toFun ψ := (ψ h)⁻¹
      map_one' := by simp
      map_mul' a b := mul_inv (a h) (b h) }
  map_one' := by ext ψ; simp
  map_mul' a b := by
    ext ψ
    show (ψ (a * b))⁻¹ = (ψ a)⁻¹ * (ψ b)⁻¹
    rw [map_mul, mul_inv]

/-- The datum of BD §4.1 for `X = ℙ¹`, `S = {0, ∞}`, `Π = μ₃` (values in `μ₃ ⊂ μ∞`):
`H = H¹(𝔾_m, μ₃) = μ₃`, `Res_S h = (h, h⁻¹)`, `H_c = Π∨`, `δ χ = χ₀ / χ_∞`,
`(h, ψ)_P = ψ(h)⁻¹`; `H → Π^S → Π` is exact.
See more: beilinson-drinfeld-hitchin, (150)-(151), §4.1.4.
Catalogue: rt-con-pairing-torsor-s-e-f-associated-torsor-e-pairing. -/
def p1Datum : PoincareResidueDatum (Fin 2) μ₃ μ₃ μ₃ (μ₃ →* μ₃) where
  res := resP1
  coboundary := coboundaryP1
  poincare := poincareP1
  poincare_coboundary h χ := by
    simp [poincareP1, coboundaryP1, resP1, Fin.prod_univ_two]
  prod_res h := by simp [resP1, Fin.prod_univ_two]
  exists_res π hπ := by
    rw [Fin.prod_univ_two] at hπ
    refine ⟨π 0, funext fun i => ?_⟩
    fin_cases i
    · rfl
    · exact (eq_inv_of_mul_eq_one_right hπ).symm
  coboundary_const ψ := mul_inv_cancel ψ

/-- The right translation `x ↦ x g` of the regular `μ₃`-set, `μ₃`-equivariant. -/
def translate (g : μ₃) : Action.ofMulAction μ₃ μ₃ ⟶ Action.ofMulAction μ₃ μ₃ :=
  ⟨↾(fun x : μ₃ => x * g), fun h => ConcreteCategory.hom_ext _ _ fun (x : μ₃) =>
    show h * x * g = h * (x * g) from mul_assoc _ _ _⟩

/-- The universal `μ₃`-torsor over the classifying groupoid `Bμ₃ = SingleObj μ₃`: the fibre is
the regular `μ₃`-torsor and the automorphism `g` acts by the translation `x ↦ x g`.
See more: beilinson-drinfeld-hitchin, §4.1.2, unnumbered.
Catalogue: rt-con-h-1-torsor-s-f-torsor-s-bung. -/
def universalTorsor : GroupoidTorsor (SingleObj μ₃) μ₃ where
  toFunctor :=
    { obj _ := Action.ofMulAction μ₃ μ₃
      map g := translate g
      map_id _ := Action.Hom.ext <| ConcreteCategory.hom_ext _ _ fun (x : μ₃) =>
        show x * 1 = x from mul_one x
      map_comp f g := Action.Hom.ext <| ConcreteCategory.hom_ext _ _ fun (x : μ₃) => by
        show x * ((show μ₃ from g) * show μ₃ from f) = x * (show μ₃ from f) * show μ₃ from g
        exact (congrArg (x * ·) (mul_comm _ _)).trans (mul_assoc _ _ _).symm }
  isTorsor _ := PicardFunctorSanity.isTorsor_regular μ₃

/-- The monodromy of `universalTorsor` is faithful: the automorphism `g ≠ 1` of the base point
moves every point of the fibre. -/
theorem universalTorsor_monodromy (g : μ₃)
    (x : (universalTorsor.toFunctor.obj (SingleObj.star μ₃)).V) (hg : g ≠ 1) :
    (universalTorsor.toFunctor.map (show SingleObj.star μ₃ ⟶ SingleObj.star μ₃ from g)).hom x
      ≠ x :=
  fun h => hg (mul_eq_left.1 (show (show μ₃ from x) * g = show μ₃ from x from h))

/-- The `H¹(𝔾_m, μ₃)`-torsor `φ_S` over the components of `Bun_{PGL₃}(ℙ¹)` (indexed by
`c ∈ μ₃ = π₀`): the regular `μ₃`-torsor on each component.
See more: beilinson-drinfeld-hitchin, §4.1.2, unnumbered.
Catalogue: rt-con-h-1-torsor-s-f-torsor-s-bung. -/
def componentTorsor : GroupoidTorsor (Discrete μ₃) μ₃ where
  toFunctor := (Functor.const _).obj (Action.ofMulAction μ₃ μ₃)
  isTorsor _ := PicardFunctorSanity.isTorsor_regular μ₃

/-- The residue map `Res_{S,F} x = (c x, x⁻¹)` on the component `c`, affine over
`Res_S h = (h, h⁻¹)` of `p1Datum`; its class is `c(F) = c`.
See more: beilinson-drinfeld-hitchin, §4.1.3, unnumbered.
Catalogue: rt-con-residue-map-ress-f-s-f-s-image-s-c. -/
def p1Residue : componentTorsor.Residue p1Datum.res where
  toFun c := fun x : μ₃ => ![c.as * x, x⁻¹]
  map_smul c h := fun (x : μ₃) => by
    funext i; fin_cases i
    · show c.as * (h * x) = h * (c.as * x); exact mul_left_comm _ _ _
    · show (h * x)⁻¹ = h⁻¹ * x⁻¹; exact mul_inv h x
  map_hom {c c'} f x := by
    obtain ⟨c⟩ := c; obtain ⟨c'⟩ := c'
    obtain rfl : c = c' := Discrete.eq_of_hom f
    rfl

/-- `p1Residue` realises every class: `c(F) = c` on the component `c`. -/
theorem p1Residue_liftingClass (c : μ₃) : p1Residue.liftingClass p1Datum.prod_res ⟨c⟩ = c := by
  simp [GroupoidTorsor.Residue.liftingClass, p1Residue, Fin.prod_univ_two]
  exact mul_inv_cancel_right c _

/-- `B ·_A C` for `A = μ₂tors`, `B = μ₄tors` (on `π₀`: `P(1 → μ₂)`, `P(1 → μ₄)` with their Picard
structures), `F = α_*` for `α : μ₂ ↪ μ₄`, and `C` the regular `A`-torsor: `b.c₁ → b'.c₂` are
`b → b' α(c₂/c₁)`.
See more: beilinson-drinfeld-hitchin, §3.4.6, unnumbered.
Catalogue: rt-con-induced-torsor-b-c-along-picard-functor. -/
def inducedTwist : TorsorTwist (DelignePicardCategory (1 : Unit →* μ₄)) μ₂ :=
  TorsorTwist.induced PicardFunctorSanity.alphaPicard
    (eqToIso (DelignePicardCategory.ext (map_one PicardFunctorSanity.alpha).symm))
    (fun _ => PicardFunctorSanity.trivHom_ext _ _) (fun _ => PicardFunctorSanity.trivHom_ext _ _)
    PicardFunctorSanity.regularTorsor

/-- The twist of `inducedTwist` is not trivial: `b.1 → b.(-1)` exists only for `b → b · (-1)`,
so `1.1` and `1.(-1)` are not isomorphic. -/
theorem inducedTwist_isEmpty_hom :
    IsEmpty ((⟨⟨1⟩, 1⟩ : inducedTwist.Obj) ⟶ ⟨⟨1⟩, Multiplicative.ofAdd 1⟩) :=
  PicardFunctorSanity.induced_isEmpty_hom

/-- `K_S•` for `ℙ¹`, `S = {0, ∞}`, `Π = μ₃`: `δ : (Π∨)^S → H¹_c(𝔾_m, Π∨)`, the
coboundary of `p1Datum`. -/
abbrev dP1 : (Fin 2 → (μ₃ →* μ₃)) →* (μ₃ →* μ₃) := p1Datum.coboundary

/-- The object of `P(K_S•) ≃ Π∨tors(ℙ¹)` given by the class `χ = id ∈ H¹_c(𝔾_m, Π∨) = Π∨`
(the `Π∨`-torsor on `ℙ¹` trivialised at `0` and `∞` with gluing `id`), for `X = ℙ¹`,
`S = {0, ∞}`, `Π = μ₃`; `P(K_S•)` is the domain of `ℓ` (`picardFunctor p1Datum`).
See more: beilinson-drinfeld-hitchin, §4.1.5, unnumbered.
Catalogue: rt-con-identification-tors-gerbes-deligne-picard-categories-p-p. -/
def p1TorsorObj : DelignePicardCategory dP1 :=
  ⟨MonoidHom.id μ₃⟩

/-- `P(K_S•)` for `ℙ¹` is connected (`π₀ = coker δ = H¹(ℙ¹, Π∨) = 0`): `p1TorsorObj` is
isomorphic to the trivial torsor `𝟙`. -/
theorem p1TorsorObj_iso_unit : Nonempty (p1TorsorObj ≅ 𝟙_ (DelignePicardCategory dP1)) :=
  ⟨Groupoid.isoEquivHom _ _ |>.symm ⟨![(MonoidHom.id μ₃)⁻¹, 1], by
    show (MonoidHom.id μ₃)⁻¹ * (1 : μ₃ →* μ₃)⁻¹ * MonoidHom.id μ₃ = 1
    simp⟩⟩

/-- `p1TorsorObj` is not the unit object: `χ = id ≠ 1` in `H¹_c(𝔾_m, Π∨)`. -/
theorem p1TorsorObj_ne_unit : p1TorsorObj ≠ 𝟙_ (DelignePicardCategory dP1) := by
  intro h
  have h1 := congrArg (fun x : DelignePicardCategory dP1 => x.as (Multiplicative.ofAdd 1)) h
  revert h1; decide

/-- `p1TorsorObj` has the non-trivial automorphism `κ = (id, id) ∈ ker δ = H⁰(ℙ¹, Π∨)`. -/
theorem p1TorsorObj_aut_nontrivial : ∃ f : p1TorsorObj ⟶ p1TorsorObj, f.1 ≠ 1 := by
  refine ⟨⟨fun _ => MonoidHom.id μ₃, by
    show MonoidHom.id μ₃ * (MonoidHom.id μ₃)⁻¹ * MonoidHom.id μ₃ = MonoidHom.id μ₃
    simp⟩, fun h => ?_⟩
  have h1 := congrFun (congrArg (fun f : Fin 2 → (μ₃ →* μ₃) => fun x => f 0 x) h)
    (Multiplicative.ofAdd 1)
  revert h1; decide

namespace RegularPicard

variable {K₁ K₀ : Type} [CommGroup K₁] [CommGroup K₀] {d : K₁ →* K₀}

/-- The morphism `κ = 1 : a → b` of `P(K•)` when `a = b` in `K⁰`. -/
def one {a b : DelignePicardCategory d} (h : a.as = b.as) : a ⟶ b :=
  ⟨1, by rw [map_one, one_mul, h]⟩

/-- The isomorphism `κ = 1 : a ≅ b` of `P(K•)` when `a = b` in `K⁰`. -/
def oneIso {a b : DelignePicardCategory d} (h : a.as = b.as) : a ≅ b where
  hom := one h
  inv := one h.symm
  hom_inv_id := DelignePicardCategory.hom_ext (mul_one 1)
  inv_hom_id := DelignePicardCategory.hom_ext (mul_one 1)

end RegularPicard

open RegularPicard in
/-- The regular torsor of the Picard category `A = P(K_S•) ≃ Π∨tors(ℙ¹)` (`S = {0, ∞}`,
`Π = μ₃`) over itself: `a · c = a ⊗ c`, `c₂/c₁ = c₂ c₁⁻¹`, all constraints `κ = 1`. `A` has
non-trivial automorphisms (`p1TorsorObj_aut_nontrivial`), so the coherence laws are not vacuous.
See more: beilinson-drinfeld-hitchin, §3.4.6, unnumbered.
Catalogue: rt-con-induced-torsor-b-c-along-picard-functor. -/
def p1RegularTorsor : PicardTorsor (DelignePicardCategory dP1) (μ₃ →* μ₃) where
  nonempty := ⟨1⟩
  act a c := a.as * c
  diff c₁ c₂ := ⟨c₂ * c₁⁻¹⟩
  diffAct a c := oneIso (mul_inv_cancel_right a.as c)
  cocycle c₁ c₂ c₃ := oneIso
    (show c₃ * c₂⁻¹ * (c₂ * c₁⁻¹) = c₃ * c₁⁻¹ by rw [mul_assoc, inv_mul_cancel_left])
  unit c := oneIso (mul_inv_cancel c).symm
  cocycle_assoc _ _ _ _ := DelignePicardCategory.hom_ext (by
    simp only [DelignePicardCategory.comp_val]; exact rfl)
  unit_left _ _ := DelignePicardCategory.hom_ext (by
    simp only [DelignePicardCategory.comp_val]; exact rfl)
  unit_right _ _ := DelignePicardCategory.hom_ext (by
    simp only [DelignePicardCategory.comp_val]; exact rfl)

end RT.Witnesses.AlgebraicGeometry.Stack.BunG.PicardFunctor
