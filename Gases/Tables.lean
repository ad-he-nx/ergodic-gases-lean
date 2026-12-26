module

public import Gases.Arithmetic

@[expose] public section
/-! Integer forms of the three residuals in Lemma 2, scaled by positive constants. -/
namespace Gases.Certificate
open Expr

def base6 : Expr := 6 + 4*X*Y - X^2 - Y^2
def q0 : Expr := -2*(X*Y+1)*(X^2-X*Y+Y^2-3)
def q1 : Expr := 9*X^4 - 33*X^3*Y + 46*X^2*Y^2 - 23*X^2 - 33*X*Y^3 + 42*X*Y +
  9*Y^4 - 23*Y^2 + 6
def q2 : Expr := 7*X^5*Y - 26*X^4*Y^2 + 5*X^4 + 42*X^3*Y^3 - 40*X^3*Y -
  26*X^2*Y^4 + 90*X^2*Y^2 - 6*X^2 + 7*X*Y^5 - 40*X*Y^3 + 24*X*Y +
  5*Y^4 - 6*Y^2 - 36
def Kcert : Expr := 100*(20736*q0 - 144*T*base6^3*q1 - T^2*(X-Y)^2*base6^4*q2) -
  186624*(1+X*Y)^2

def b0 : Expr := 5*X^4 - 11*X^3*Y + 7*X^2*Y^2 + 12*X^2 - X*Y^3 + 12*X*Y + 72
def b1 : Expr := 9*X^6 - 35*X^5*Y + 40*X^4*Y^2 + 24*X^4 - 26*X^3*Y^3 -
  96*X^3*Y + 9*X^2*Y^4 + 24*X^2*Y^2 + 36*X^2 - X*Y^5 + 12*X*Y^3 - 270*X*Y +
  126*Y^2 - 108
def Bcert : Expr := 20*(20736*b0 + 288*T*base6^2*b1 + T^2*X*(X-Y)^3*base6^6) -
  2239488*(1-X*Y)

def Pcert : Expr := 4*T*(1-Y)*(2*X*Y-3*X-3*Y)^2*(8*X*Y-12*X-9*Y+9) + 9*(9-8*Y)

def unit : Edge := ⟨0,1,1⟩
def signed : Edge := ⟨-1,1,1⟩
def par : Edge := ⟨-192,135,320⟩

end Gases.Certificate
