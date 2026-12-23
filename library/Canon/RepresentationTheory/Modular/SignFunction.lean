import Canon.RepresentationTheory.Modular.Weyl.Basic


noncomputable section

inductive ModularCase (k : Type*) [Field k] where
  | charP : ModularCase k
  | rootOfUnity (ζ : kˣ) : ModularCase k

namespace ModularCase

variable {k : Type*} [Field k]

def zeta : ModularCase k → kˣ
  | charP => 1
  | rootOfUnity ζ => ζ

def parameter : ModularCase k → ℕ
  | charP => ringChar k
  | rootOfUnity ζ => orderOf ζ

end ModularCase

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

def IsSymmetriser (d : ι → ℤ) : Prop :=
  (∀ i, 0 < d i) ∧ (∀ i j, d i * P.pairing j i = d j * P.pairing i j) ∧
    ∀ i, d i = 1 ∨ ∃ j, P.pairing i j ≠ 0 ∧ d j = 1

def zetaSign {G : Type*} [CommGroup G] (ζ : G) (dα : ι → ℤ) (α : ι) (l : M) : G :=
  ζ ^ (dα α * min (P.coroot' α l) 0)

def zetaSignSymmetrised {G : Type*} [CommGroup G] (ζ : G) (dα : ι → ℤ) (_ : P.IsSymmetriser dα)
    (α : ι) (l : M) : G :=
  P.zetaSign ζ dα α l

def paritySign (α : ι) (l : M) : ℤˣ :=
  (-1 : ℤˣ) ^ min (P.coroot' α l) 0

def zetaSignTriple {G : Type*} [CommGroup G] (ζ : G) (dα : ι → ℤ) (α : ι) (ν μ l : M) : G :=
  P.zetaSign ζ dα α (μ - ν) * P.zetaSign ζ dα α (l - μ) * (P.zetaSign ζ dα α (l - ν))⁻¹

def zetaSignTripleSymmetrised {G : Type*} [CommGroup G] (ζ : G) (dα : ι → ℤ)
    (_ : P.IsSymmetriser dα) (α : ι) (ν μ l : M) : G :=
  P.zetaSignTriple ζ dα α ν μ l

def paritySignTriple (α : ι) (ν μ l : M) : ℤˣ :=
  P.paritySign α (μ - ν) * P.paritySign α (l - μ) * P.paritySign α (l - ν)

def bracketCocycle {K : Type*} [Field K] (d : M → M → ι → K) (α : ι) (ν μ l : M) : K :=
  (d μ ν α)⁻¹ * (d l μ α)⁻¹ * d l ν α

namespace Base

variable {P} [Fintype ι] (b : P.Base)

open scoped Classical in
def bracketRatioWeyl {K : Type*} [Field K] (d : M → M → ι → K) (μ l : M) (w : P.weylGroup) : K :=
  ∏ α ∈ Finset.univ.filter (fun α => b.IsPos α ∧ ¬ b.IsPos (P.weylGroupToPerm w⁻¹ α)), d μ l α

open scoped Classical in
def bracketCocycleWeyl {K : Type*} [Field K] (d : M → M → ι → K) (ν μ l : M)
    (w : P.weylGroup) : K :=
  ∏ α ∈ Finset.univ.filter (fun α => b.IsPos α ∧ ¬ b.IsPos (P.weylGroupToPerm w⁻¹ α)),
    bracketCocycle d α ν μ l

open scoped Classical in
def zetaSignWeyl {G : Type*} [CommGroup G] (ζ : G) (dα : ι → ℤ) (ν μ l : M)
    (w : P.weylGroup) : G :=
  ∏ α ∈ Finset.univ.filter (fun α => b.IsPos α ∧ ¬ b.IsPos (P.weylGroupToPerm w⁻¹ α)),
    P.zetaSignTriple ζ dα α ν μ l

open scoped Classical in
def paritySignWeyl (ν μ l : M) (w : P.weylGroup) : ℤˣ :=
  ∏ α ∈ Finset.univ.filter (fun α => b.IsPos α ∧ ¬ b.IsPos (P.weylGroupToPerm w⁻¹ α)),
    P.paritySignTriple α ν μ l

open scoped Classical in
def reflectionSign (ν : M) (β : ι) (y : P.weylGroup) : ℤˣ :=
  ∏ γ ∈ Finset.univ.filter (fun γ => b.IsPos γ ∧ ¬ b.IsPos (P.weylGroupToPerm y⁻¹ γ)),
    (-1 : ℤˣ) ^ (min (P.coroot' γ ν) 0 - min (P.coroot' γ (P.reflection β ν)) 0)

open scoped Classical in
def reflectionVPower {G : Type*} [CommGroup G] (v : G) (dα : ι → ℤ) (ν : M) (β : ι)
    (y : P.weylGroup) : G :=
  ∏ γ ∈ Finset.univ.filter (fun γ => b.IsPos γ ∧ ¬ b.IsPos (P.weylGroupToPerm y⁻¹ γ)),
    v ^ (dα γ * (min (P.coroot' γ ν) 0 - min (P.coroot' γ (P.reflection β ν)) 0))

def reflectionVPowerSymmetrised {G : Type*} [CommGroup G] (v : G) (dα : ι → ℤ)
    (_ : P.IsSymmetriser dα) (ν : M) (β : ι) (y : P.weylGroup) : G :=
  b.reflectionVPower v dα ν β y

end Base

end RootPairing

end
