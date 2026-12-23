import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory

/-!
# Modular objects in symmetric monoidal bicategories

The generators of the modular presentation, interpreted in an arbitrary symmetric monoidal
bicategory (`ModularObjectData`), and the relations of the ribbon, modular and anomaly-free modular
presentations as predicates on parallel 2-morphisms. An object carrying such data in which all
relations hold is a ribbon, modular or anomaly-free modular object.

Composition is diagrammatic: the pants are `X ⊗ X ⟶ X`, and `(f ⊗ 1) ≫ g` applies `f` first.
The associators, unitors, interchanges and hexagonators of the ambient bicategory are written out.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe w v u

variable (B : Type u) [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- The generators of the modular presentation in a symmetric monoidal bicategory: an object, the
pants, copants, cup and cap, five pairs of 2-morphisms which the relations make inverse to each
other, and four pairs of 2-morphisms, a 2-morphism and its dagger, which the relations make units
and counits of the two biadjunctions. No relation is imposed.


-/
structure ModularObjectData where
  /-- The circle. -/
  obj : B
  /-- The pair of pants. -/
  pants : tensorObj obj obj ⟶ obj
  /-- The copants. -/
  copants : obj ⟶ (tensorObj obj obj)
  /-- The cup, from the unit object. -/
  cup : unit ⟶ obj
  /-- The cap, to the unit object. -/
  cap : obj ⟶ unit
  /-- `α`, from the left to the right bracketing of the pants. -/
  alpha : tensorHom pants (𝟙 obj) ≫ pants ⟶ (associator obj obj obj).hom ≫
    tensorHom (𝟙 obj) pants ≫ pants
  /-- The generator inverse to `α`. -/
  alphaInv : (associator obj obj obj).hom ≫ tensorHom (𝟙 obj) pants ≫ pants ⟶
    tensorHom pants (𝟙 obj) ≫ pants
  /-- `ρ`, removing a cup from the right leg. -/
  rho : (rightUnitor obj).hom ≫ tensorHom (𝟙 obj) cup ≫ pants ⟶ 𝟙 obj
  /-- The generator inverse to `ρ`. -/
  rhoInv : 𝟙 obj ⟶ (rightUnitor obj).hom ≫ tensorHom (𝟙 obj) cup ≫ pants
  /-- `λ`, removing a cup from the left leg. -/
  lambda : (leftUnitor obj).inv ≫ tensorHom cup (𝟙 obj) ≫ pants ⟶ 𝟙 obj
  /-- The generator inverse to `λ`. -/
  lambdaInv : 𝟙 obj ⟶ (leftUnitor obj).inv ≫ tensorHom cup (𝟙 obj) ≫ pants
  /-- `β`, the braiding of the pants. -/
  beta : pants ⟶ braiding obj obj ≫ pants
  /-- The generator inverse to `β`. -/
  betaInv : braiding obj obj ≫ pants ⟶ pants
  /-- `θ`, the twist. -/
  theta : 𝟙 obj ⟶ 𝟙 obj
  /-- The generator inverse to `θ`. -/
  thetaInv : 𝟙 obj ⟶ 𝟙 obj
  /-- `η`, the unit showing the copants right adjoint to the pants. -/
  eta : 𝟙 (tensorObj obj obj) ⟶ pants ≫ copants
  /-- `η†`, the counit showing the copants left adjoint to the pants. -/
  etaDag : pants ≫ copants ⟶ 𝟙 (tensorObj obj obj)
  /-- `ε`, the counit showing the copants right adjoint to the pants. -/
  eps : copants ≫ pants ⟶ 𝟙 obj
  /-- `ε†`, the unit showing the copants left adjoint to the pants. -/
  epsDag : 𝟙 obj ⟶ copants ≫ pants
  /-- `ν`, the unit showing the cap right adjoint to the cup. -/
  nu : 𝟙 unit ⟶ cup ≫ cap
  /-- `ν†`, the counit showing the cap left adjoint to the cup. -/
  nuDag : cup ≫ cap ⟶ 𝟙 unit
  /-- `μ`, the counit showing the cap right adjoint to the cup. -/
  mu : cap ≫ cup ⟶ 𝟙 obj
  /-- `μ†`, the unit showing the cap left adjoint to the cup. -/
  muDag : 𝟙 obj ⟶ cap ≫ cup

variable {B}

namespace ModularObjectData

variable (d : ModularObjectData B)

/-- The first route of the pentagon: `α`, an interchange, then `α`, with the associativity squares
of the ambient bicategory written out.

-/
def pentagonTop :
    tensorHom (tensorHom d.pants (𝟙 d.obj)) (𝟙 d.obj) ≫ tensorHom d.pants (𝟙 d.obj) ≫ d.pants ⟶
      (associator (tensorObj d.obj d.obj) d.obj d.obj).hom ≫
        (associator d.obj d.obj (tensorObj d.obj d.obj)).hom ≫
        tensorHom (𝟙 d.obj) (tensorHom (𝟙 d.obj) d.pants) ≫ tensorHom (𝟙 d.obj) d.pants ≫ d.pants :=
  (tensorHom (tensorHom d.pants (𝟙 d.obj)) (𝟙 d.obj)) ◁ d.alpha ⊗≫
    (associatorNatFirst d.pants d.obj d.obj).hom ▷ (tensorHom (𝟙 d.obj) d.pants ≫ d.pants) ⊗≫
    (associator (tensorObj d.obj d.obj) d.obj d.obj).hom ◁ (interchange d.pants d.pants).hom ▷
      d.pants ⊗≫
    (associator (tensorObj d.obj d.obj) d.obj d.obj).hom ◁
      tensorHom (𝟙 (tensorObj d.obj d.obj)) d.pants ◁ d.alpha ⊗≫
    (associator (tensorObj d.obj d.obj) d.obj d.obj).hom ◁
      (associatorNatThird d.obj d.obj d.pants).hom ▷ (tensorHom (𝟙 d.obj) d.pants ≫ d.pants) ⊗≫ 𝟙 _

/-- The second route of the pentagon: `α` three times, closed by the pentagonator of the ambient
bicategory. -/
def pentagonBottom :
    tensorHom (tensorHom d.pants (𝟙 d.obj)) (𝟙 d.obj) ≫ tensorHom d.pants (𝟙 d.obj) ≫ d.pants ⟶
      (associator (tensorObj d.obj d.obj) d.obj d.obj).hom ≫
        (associator d.obj d.obj (tensorObj d.obj d.obj)).hom ≫
        tensorHom (𝟙 d.obj) (tensorHom (𝟙 d.obj) d.pants) ≫ tensorHom (𝟙 d.obj) d.pants ≫ d.pants :=
  𝟙 _ ⊗≫
    ((compTensorRight (tensorHom d.pants (𝟙 d.obj)) d.pants d.obj).hom ≫
      tensorHom₂ d.alpha (𝟙 (𝟙 d.obj)) ≫
      (comp₃TensorRight (associator d.obj d.obj d.obj).hom (tensorHom (𝟙 d.obj) d.pants) d.pants
        d.obj).inv) ▷ d.pants ⊗≫
    (tensorHom ((associator d.obj d.obj d.obj).hom) (𝟙 d.obj) ≫
      tensorHom (tensorHom (𝟙 d.obj) d.pants) (𝟙 d.obj)) ◁ d.alpha ⊗≫
    tensorHom ((associator d.obj d.obj d.obj).hom) (𝟙 d.obj) ◁
      (associatorNatSecond d.obj d.pants d.obj).hom ▷ (tensorHom (𝟙 d.obj) d.pants ≫ d.pants) ⊗≫
    (tensorHom ((associator d.obj d.obj d.obj).hom) (𝟙 d.obj) ≫
        (associator d.obj (tensorObj d.obj d.obj) d.obj).hom) ◁
      ((compTensorLeft d.obj (tensorHom d.pants (𝟙 d.obj)) d.pants).hom ≫
        tensorHom₂ (𝟙 (𝟙 d.obj)) d.alpha ≫
        (comp₃TensorLeft d.obj (associator d.obj d.obj d.obj).hom (tensorHom (𝟙 d.obj) d.pants)
          d.pants).inv) ▷ d.pants ⊗≫
    (pentagonator d.obj d.obj d.obj d.obj).hom ▷
      (tensorHom (𝟙 d.obj) (tensorHom (𝟙 d.obj) d.pants) ≫ tensorHom (𝟙 d.obj) d.pants ≫
        d.pants) ⊗≫ 𝟙 _

/-- The route of the unit triangle through `ρ` alone.

-/
def triangleDirect :
    tensorHom ((rightUnitor d.obj).hom) (𝟙 d.obj) ≫
      tensorHom (tensorHom (𝟙 d.obj) d.cup) (𝟙 d.obj) ≫
        tensorHom d.pants (𝟙 d.obj) ≫ d.pants ⟶ d.pants :=
  𝟙 _ ⊗≫
    ((comp₃TensorRight (rightUnitor d.obj).hom (tensorHom (𝟙 d.obj) d.cup) d.pants d.obj).hom ≫
      tensorHom₂ d.rho (𝟙 (𝟙 d.obj)) ≫ (tensorId d.obj d.obj).hom) ▷ d.pants ⊗≫ 𝟙 _

/-- The route of the unit triangle through `α` and `λ`, closed by the middle unit 2-cell of the
ambient bicategory.

-/
def triangleViaAlpha :
    tensorHom ((rightUnitor d.obj).hom) (𝟙 d.obj) ≫
      tensorHom (tensorHom (𝟙 d.obj) d.cup) (𝟙 d.obj) ≫
        tensorHom d.pants (𝟙 d.obj) ≫ d.pants ⟶ d.pants :=
  𝟙 _ ⊗≫
    (tensorHom ((rightUnitor d.obj).hom) (𝟙 d.obj) ≫
      tensorHom (tensorHom (𝟙 d.obj) d.cup) (𝟙 d.obj)) ◁ d.alpha ⊗≫
    tensorHom ((rightUnitor d.obj).hom) (𝟙 d.obj) ◁
      (associatorNatSecond d.obj d.cup d.obj).hom ▷ (tensorHom (𝟙 d.obj) d.pants ≫ d.pants) ⊗≫
    (tensorHom ((rightUnitor d.obj).hom) (𝟙 d.obj) ≫ (associator d.obj unit d.obj).hom) ◁
      ((compTensorLeft d.obj (tensorHom d.cup (𝟙 d.obj)) d.pants).hom ≫
        tensorHom₂ (𝟙 (𝟙 d.obj)) (𝟙 _ ⊗≫ (leftUnitor d.obj).unit.hom ▷ (tensorHom d.cup (𝟙 d.obj) ≫
          d.pants) ⊗≫
          (leftUnitor d.obj).hom ◁ d.lambda ≫ (ρ_ (leftUnitor d.obj).hom).hom)) ▷ d.pants ⊗≫
    (middleUnit d.obj d.obj).hom ▷ d.pants ⊗≫ 𝟙 _

/-- The route of the hexagon that braids past a product: `α`, `β`, `α`, closed by the hexagonator
of the ambient bicategory.

-/
def hexagonTop :
    tensorHom d.pants (𝟙 d.obj) ≫ d.pants ⟶
      tensorHom (braiding d.obj d.obj) (𝟙 d.obj) ≫ (associator d.obj d.obj d.obj).hom ≫
        tensorHom (𝟙 d.obj) (braiding d.obj d.obj) ≫ tensorHom (𝟙 d.obj) d.pants ≫ d.pants :=
  d.alpha ⊗≫ ((associator d.obj d.obj d.obj).hom ≫ tensorHom (𝟙 d.obj) d.pants) ◁ d.beta ⊗≫
    (associator d.obj d.obj d.obj).hom ◁ (braidingNat (𝟙 d.obj) d.pants).hom ▷ d.pants ⊗≫
    ((associator d.obj d.obj d.obj).hom ≫ braiding d.obj (tensorObj d.obj d.obj)) ◁ d.alpha ⊗≫
    (hexagonatorForward d.obj d.obj d.obj).hom ▷ (tensorHom (𝟙 d.obj) d.pants ≫ d.pants) ⊗≫ 𝟙 _

/-- The route of the hexagon that braids past one factor at a time: `β`, `α`, `β`.

-/
def hexagonBottom :
    tensorHom d.pants (𝟙 d.obj) ≫ d.pants ⟶
      tensorHom (braiding d.obj d.obj) (𝟙 d.obj) ≫ (associator d.obj d.obj d.obj).hom ≫
        tensorHom (𝟙 d.obj) (braiding d.obj d.obj) ≫ tensorHom (𝟙 d.obj) d.pants ≫ d.pants :=
  (tensorHom₂ d.beta (𝟙 (𝟙 d.obj)) ≫ (compTensorRight (braiding d.obj d.obj) d.pants d.obj).inv) ▷
      d.pants ⊗≫
    tensorHom (braiding d.obj d.obj) (𝟙 d.obj) ◁ d.alpha ⊗≫
    (tensorHom (braiding d.obj d.obj) (𝟙 d.obj) ≫ (associator d.obj d.obj d.obj).hom) ◁
      (tensorHom₂ (𝟙 (𝟙 d.obj)) d.beta ≫
        (compTensorLeft d.obj (braiding d.obj d.obj) d.pants).inv) ▷ d.pants ⊗≫ 𝟙 _

/-- The square of `β` followed by a twist on each leg of the pants. -/
def doubleBraidTwist : d.pants ⟶ d.pants :=
  d.beta ≫ braiding d.obj d.obj ◁ d.beta ⊗≫ (syllepsis d.obj d.obj).inv ▷ d.pants ⊗≫
    ((tensorId d.obj d.obj).inv ≫ tensorHom₂ d.theta d.theta ≫ (tensorId d.obj d.obj).hom) ▷
      d.pants ⊗≫
      𝟙 _

/-- The left Frobeniusator `φl`: `η`, then `α`, then `ε`.

-/
def leftFrobeniusator :
    tensorHom (𝟙 d.obj) d.copants ≫ (associator d.obj d.obj d.obj).inv ≫
      tensorHom d.pants (𝟙 d.obj) ⟶
      d.pants ≫ d.copants :=
  𝟙 _ ⊗≫
    (tensorHom (𝟙 d.obj) d.copants ≫ (associator d.obj d.obj d.obj).inv ≫
      tensorHom d.pants (𝟙 d.obj)) ◁ d.eta ⊗≫
    (tensorHom (𝟙 d.obj) d.copants ≫ (associator d.obj d.obj d.obj).inv) ◁ d.alpha ▷ d.copants ⊗≫
    tensorHom (𝟙 d.obj) d.copants ◁ (associator d.obj d.obj d.obj).counit.hom ▷
      (tensorHom (𝟙 d.obj) d.pants ≫ d.pants ≫ d.copants) ⊗≫
    ((compTensorLeft d.obj d.copants d.pants).hom ≫ tensorHom₂ (𝟙 (𝟙 d.obj)) d.eps ≫
      (tensorId d.obj d.obj).hom) ▷ (d.pants ≫ d.copants) ⊗≫ 𝟙 _

/-- The composite required to invert `φl`: `ε†`, then the inverse of `α`, then `η†`.

-/
def leftFrobeniusatorInv :
    d.pants ≫ d.copants ⟶
      tensorHom (𝟙 d.obj) d.copants ≫ (associator d.obj d.obj d.obj).inv ≫
        tensorHom d.pants (𝟙 d.obj) :=
  𝟙 _ ⊗≫
    ((tensorId d.obj d.obj).inv ≫ tensorHom₂ (𝟙 (𝟙 d.obj)) d.epsDag ≫
      (compTensorLeft d.obj d.copants d.pants).inv) ▷ (d.pants ≫ d.copants) ⊗≫
    tensorHom (𝟙 d.obj) d.copants ◁ (associator d.obj d.obj d.obj).counit.inv ▷
      (tensorHom (𝟙 d.obj) d.pants ≫ d.pants ≫ d.copants) ⊗≫
    (tensorHom (𝟙 d.obj) d.copants ≫ (associator d.obj d.obj d.obj).inv) ◁ d.alphaInv ▷ d.copants ⊗≫
    (tensorHom (𝟙 d.obj) d.copants ≫ (associator d.obj d.obj d.obj).inv ≫
      tensorHom d.pants (𝟙 d.obj)) ◁
      d.etaDag ⊗≫ 𝟙 _

/-- The right Frobeniusator `φr`, the left one rotated about the vertical axis: `η`, then the
inverse of `α`, then `ε`.

-/
def rightFrobeniusator :
    tensorHom d.copants (𝟙 d.obj) ≫ (associator d.obj d.obj d.obj).hom ≫
      tensorHom (𝟙 d.obj) d.pants ⟶
      d.pants ≫ d.copants :=
  𝟙 _ ⊗≫
    (tensorHom d.copants (𝟙 d.obj) ≫ (associator d.obj d.obj d.obj).hom ≫
      tensorHom (𝟙 d.obj) d.pants) ◁ d.eta ⊗≫
    tensorHom d.copants (𝟙 d.obj) ◁ d.alphaInv ▷ d.copants ⊗≫
    ((compTensorRight d.copants d.pants d.obj).hom ≫ tensorHom₂ d.eps (𝟙 (𝟙 d.obj)) ≫
      (tensorId d.obj d.obj).hom) ▷ (d.pants ≫ d.copants) ⊗≫ 𝟙 _

/-- The composite required to invert `φr`: `ε†`, then `α`, then `η†`.

-/
def rightFrobeniusatorInv :
    d.pants ≫ d.copants ⟶
      tensorHom d.copants (𝟙 d.obj) ≫ (associator d.obj d.obj d.obj).hom ≫
        tensorHom (𝟙 d.obj) d.pants :=
  𝟙 _ ⊗≫
    ((tensorId d.obj d.obj).inv ≫ tensorHom₂ d.epsDag (𝟙 (𝟙 d.obj)) ≫
      (compTensorRight d.copants d.pants d.obj).inv) ▷ (d.pants ≫ d.copants) ⊗≫
    tensorHom d.copants (𝟙 d.obj) ◁ d.alpha ▷ d.copants ⊗≫
    (tensorHom d.copants (𝟙 d.obj) ≫ (associator d.obj d.obj d.obj).hom ≫
      tensorHom (𝟙 d.obj) d.pants) ◁
      d.etaDag ⊗≫ 𝟙 _

/-- Open a handle in the cylinder by `ε†`, act by `p` on its left and `q` on its right leg, and
close it by `ε`. -/
def handleInsertion (p q : 𝟙 d.obj ⟶ 𝟙 d.obj) : 𝟙 d.obj ⟶ 𝟙 d.obj :=
  d.epsDag ⊗≫
    d.copants ◁ ((tensorId d.obj d.obj).inv ≫ tensorHom₂ p q ≫ (tensorId d.obj d.obj).hom) ▷
      d.pants ⊗≫
    d.eps

/-- The composite of `μ†` and `μ` on the cylinder. -/
def cutAndCap : 𝟙 d.obj ⟶ 𝟙 d.obj :=
  d.muDag ≫ d.mu

/-- A 2-morphism of the cylinder, placed in the middle of the sphere `cup ≫ cap`. -/
def onSphere (p : 𝟙 d.obj ⟶ 𝟙 d.obj) : d.cup ≫ 𝟙 d.obj ≫ d.cap ⟶ d.cup ≫ 𝟙 d.obj ≫ d.cap :=
  d.cup ◁ p ▷ d.cap

/-- The 30 relations of the ribbon presentation: ten inverse laws, pentagon and triangle, the
hexagon and the two twist laws, four rigidity laws, the ribbon law, eight triangle laws and
pivotality on the sphere with the legs in both orders.

-/
inductive RibbonRelation : ∀ {a b : B} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop
  | alpha_alphaInv : RibbonRelation (d.alpha ≫ d.alphaInv) (𝟙 _)
  | alphaInv_alpha : RibbonRelation (d.alphaInv ≫ d.alpha) (𝟙 _)
  | rho_rhoInv : RibbonRelation (d.rho ≫ d.rhoInv) (𝟙 _)
  | rhoInv_rho : RibbonRelation (d.rhoInv ≫ d.rho) (𝟙 _)
  | lambda_lambdaInv : RibbonRelation (d.lambda ≫ d.lambdaInv) (𝟙 _)
  | lambdaInv_lambda : RibbonRelation (d.lambdaInv ≫ d.lambda) (𝟙 _)
  | beta_betaInv : RibbonRelation (d.beta ≫ d.betaInv) (𝟙 _)
  | betaInv_beta : RibbonRelation (d.betaInv ≫ d.beta) (𝟙 _)
  | theta_thetaInv : RibbonRelation (d.theta ≫ d.thetaInv) (𝟙 _)
  | thetaInv_theta : RibbonRelation (d.thetaInv ≫ d.theta) (𝟙 _)
  | pentagon : RibbonRelation d.pentagonTop d.pentagonBottom
  | triangle : RibbonRelation d.triangleViaAlpha d.triangleDirect
  | hexagon : RibbonRelation d.hexagonTop d.hexagonBottom
  | twist_pants :
      RibbonRelation (𝟙 _ ⊗≫ d.pants ◁ d.theta ⊗≫ 𝟙 d.pants) d.doubleBraidTwist
  | twist_cup : RibbonRelation (d.cup ◁ d.theta) (𝟙 _)
  | leftRigidity_hom_inv :
      RibbonRelation (d.leftFrobeniusator ≫ d.leftFrobeniusatorInv) (𝟙 _)
  | leftRigidity_inv_hom :
      RibbonRelation (d.leftFrobeniusatorInv ≫ d.leftFrobeniusator) (𝟙 _)
  | rightRigidity_hom_inv :
      RibbonRelation (d.rightFrobeniusator ≫ d.rightFrobeniusatorInv) (𝟙 _)
  | rightRigidity_inv_hom :
      RibbonRelation (d.rightFrobeniusatorInv ≫ d.rightFrobeniusator) (𝟙 _)
  | ribbon :
      RibbonRelation ((d.cup ≫ d.copants) ◁ tensorHom₂ d.theta (𝟙 (𝟙 d.obj)))
        ((d.cup ≫ d.copants) ◁ tensorHom₂ (𝟙 (𝟙 d.obj)) d.theta)
  | pants_left_triangle :
      RibbonRelation (leftZigzag d.eta d.eps) ((λ_ _).hom ≫ (ρ_ _).inv)
  | pants_right_triangle :
      RibbonRelation (rightZigzag d.eta d.eps) ((ρ_ _).hom ≫ (λ_ _).inv)
  | pantsDag_left_triangle :
      RibbonRelation (leftZigzag d.epsDag d.etaDag) ((λ_ _).hom ≫ (ρ_ _).inv)
  | pantsDag_right_triangle :
      RibbonRelation (rightZigzag d.epsDag d.etaDag) ((ρ_ _).hom ≫ (λ_ _).inv)
  | cup_left_triangle :
      RibbonRelation (leftZigzag d.nu d.mu) ((λ_ _).hom ≫ (ρ_ _).inv)
  | cup_right_triangle :
      RibbonRelation (rightZigzag d.nu d.mu) ((ρ_ _).hom ≫ (λ_ _).inv)
  | cupDag_left_triangle :
      RibbonRelation (leftZigzag d.muDag d.nuDag) ((λ_ _).hom ≫ (ρ_ _).inv)
  | cupDag_right_triangle :
      RibbonRelation (rightZigzag d.muDag d.nuDag) ((ρ_ _).hom ≫ (λ_ _).inv)
  | pivotality :
      RibbonRelation (d.onSphere (d.handleInsertion d.cutAndCap (𝟙 _))) (𝟙 _)
  | pivotality_rotated :
      RibbonRelation (d.onSphere (d.handleInsertion (𝟙 _) d.cutAndCap)) (𝟙 _)

/-- The 32 relations of the modular presentation: those of the ribbon presentation and modularity,
which equates a handle carrying opposite twists with `μ†` followed by `μ`, with the legs in both
orders.

-/
inductive ModularRelation : ∀ {a b : B} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop
  | ofRibbon {a b : B} {f g : a ⟶ b} {p q : f ⟶ g} :
      d.RibbonRelation p q → ModularRelation p q
  | modularity : ModularRelation (d.handleInsertion d.theta d.thetaInv) d.cutAndCap
  | modularity_rotated : ModularRelation (d.handleInsertion d.thetaInv d.theta) d.cutAndCap

/-- The 33 relations of the anomaly-free modular presentation: those of the modular presentation
and triviality of the anomaly, the composite of `ε†`, a twist and `ε` on the sphere.

-/
inductive AnomalyFreeRelation : ∀ {a b : B} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop
  | ofModular {a b : B} {f g : a ⟶ b} {p q : f ⟶ g} :
      d.ModularRelation p q → AnomalyFreeRelation p q
  | anomaly_trivial : AnomalyFreeRelation (d.onSphere (d.handleInsertion d.theta (𝟙 _))) (𝟙 _)

/-- The data satisfy the relations of the ribbon presentation.

-/
def IsRibbon : Prop :=
  ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄ ⦃p q : f ⟶ g⦄, d.RibbonRelation p q → p = q

/-- The data form a modular object: they satisfy the relations of the modular presentation.

-/
def IsModular : Prop :=
  ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄ ⦃p q : f ⟶ g⦄, d.ModularRelation p q → p = q

/-- The data form an anomaly-free modular object: they satisfy the relations of the anomaly-free
modular presentation.

-/
def IsAnomalyFree : Prop :=
  ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄ ⦃p q : f ⟶ g⦄, d.AnomalyFreeRelation p q → p = q

end ModularObjectData

end Canon
