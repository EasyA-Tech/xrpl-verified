(set-logic QF_UFBV)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun code () (_ BitVec 32))
(assert
 (let ((?x157 (ite (and (bvsge code (_ bv100 32)) (bvsle code (_ bv2147483647 32))) (_ bv1 64) (_ bv0 64))))
(let ((?x478 ((_ extract 31 31) code)))
(let ((?x6006 (concat ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 ?x478 code)))
(let ((?x319 (concat (_ bv0 63) (ite (bvsle (_ bv100 64) ?x6006) (_ bv1 1) (_ bv0 1)))))
(let (($x1433 (or (and true (and (distinct ?x319 ?x157) true)))))
(let (($x160 (not (or true))))
(or $x160 $x1433))))))))
(check-sat)
