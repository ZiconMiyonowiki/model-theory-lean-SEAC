import SEAC.FlagKernel
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# A generic specialization belongs to the same orbit
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical ENat

variable {ι : Type} [Fintype ι] {K : Base} {x y : ι → ℂ}

theorem quotient_coheight {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime]
    {d : ℕ} (hd : ringKrullDim (R ⧸ I) = d) :
    Order.coheight (⟨I,hI⟩ : PrimeSpectrum R) = d := by
  apply WithBot.coe_eq_coe.mp
  rw [Order.coheight_eq_krullDim_Ici,WithBot.coe_natCast]
  rw [ringKrullDim_quotient] at hd
  exact hd

theorem eq_of_le_of_quotients {R : Type} [CommRing R] {I J : Ideal R}
    [hI : I.IsPrime] [hJ : J.IsPrime] (h : I ≤ J)
    {d : ℕ} (hi : ringKrullDim (R ⧸ I) = d) (hj : ringKrullDim (R ⧸ J) = d) :
    I = J := by
  by_contra hn
  have hlt : (⟨I,hI⟩ : PrimeSpectrum R) < ⟨J,hJ⟩ := lt_of_le_of_ne h (fun e => hn
    (congrArg PrimeSpectrum.asIdeal e))
  have hs := Order.coheight_strictAnti hlt (by rw [quotient_coheight J hj]; exact ENat.natCast_lt_top _)
  rw [quotient_coheight I hi,quotient_coheight J hj] at hs
  exact lt_irrefl _ hs

theorem kernel_eq_of_generic
    (h : RingHom.ker (MvPolynomial.aeval (R := K) x) ≤
      RingHom.ker (MvPolynomial.aeval (R := K) y))
    (hd : td K (range x) = td K (range y)) :
    RingHom.ker (MvPolynomial.aeval (R := K) x) =
      RingHom.ker (MvPolynomial.aeval (R := K) y) := by
  obtain ⟨d,hx,hx'⟩ := SEAC.tuple_dimension K x
  obtain ⟨e,hy,hy'⟩ := SEAC.tuple_dimension K y
  have eq : (d : Cardinal) = e := hx'.symm.trans (hd.trans hy')
  have he : d = e := by exact_mod_cast eq
  have hp := RingHom.ker_isPrime (MvPolynomial.aeval (R := K) x)
  have hq := RingHom.ker_isPrime (MvPolynomial.aeval (R := K) y)
  exact eq_of_le_of_quotients h hx (he.symm ▸ hy)

theorem orbit_of_generic (hK : FiniteBase K)
    (h : RingHom.ker (MvPolynomial.aeval (R := K) x) ≤
      RingHom.ker (MvPolynomial.aeval (R := K) y))
    (hd : td K (range x) = td K (range y)) :
    ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ σ ∘ x = y :=
  sameKernel_orbit hK (kernel_eq_of_generic h hd)

end SEAC.Flag
