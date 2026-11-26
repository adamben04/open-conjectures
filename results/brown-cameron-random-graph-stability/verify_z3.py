"""Independent symbolic checks of determinant closure and the two moment-ratio limits."""
import z3 as z

def unsat(label, hyp, neg):
    s=z.SolverFor('QF_NRA'); s.add(*hyp,neg); out=s.check()
    assert out==z.unsat,(label,out); print(label,':',out)

a,b,c,d,A,B,C,D=z.Reals('a b c d A B C D')
f=[a,b,c,d];g=[A,B,C,D]
h=[sum(f[j]*g[i-j] for j in range(i+1)) for i in range(4)]
unsat('convolution preserves the necessary Hurwitz minor',
      [a>=0,b>=0,A>=0,B>=0,b*c>=a*d,B*C>=A*D],h[1]*h[2]<h[0]*h[3])
q,l,R=z.Reals('q lam R')
m=[l,l*R,l*R**2*q,l*R**3*q**3]
unsat('second quotient limit constant',[],m[1]*m[1]*q != l*m[2])
unsat('third quotient limit constant',[],m[1]*m[2]*q*q != l*m[3])
unsat('top count >=1 and threshold imply strictly negative minor',
      [a>=1,b>=0,c>=0,d>0,b*c<d],b*c>=a*d)
