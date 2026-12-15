// Appended to a translation unit by bridge.py. Test each possible encoder input
// in range and all full-width candidate length headers, including unused codes.
int main() {
    if(!signingCases()) return 9;
    std::cout<<"All 12 signing prefix selections matched the model.\n";
    using Bytes = std::vector<unsigned char>;
    Serializer s;
    auto byte = [](int x) { return static_cast<unsigned char>(x); };
    for (int n=0; n<=918744; ++n) {
        s.data_.clear();
        s.addEncoded(n);
        Bytes expected;
        if (n<=192) expected={byte(n)};
        else if (n<=12480) expected={byte(193+((n-193)>>8)),byte(n-193)};
        else expected={byte(241+((n-12481)>>16)),byte((n-12481)>>8),byte(n-12481)};
        if (s.data_!=expected || Serializer::encodeLengthLength(n)!=expected.size()) return 1;
        s.data_.push_back(77);
        SerialIter rd{s.data_.data(),s.data_.size()};
        if (rd.getVLDataLength()!=n || rd.remain_!=1 || rd.get8()!=77) return 2;
    }
    std::size_t accepted=0, rejected=0;
    for (int a=0;a<256;++a) {
        int width = a<=192 || a==255 ? 1 : (a<=240 ? 2 : 3);
        for (int i=0; i<(1<<(8*(width-1))); ++i) {
            unsigned char data[3]={byte(a),byte(width==2?i:i>>8),byte(i)};
            SerialIter rd{data,std::size_t(width)};
            int expected = a<=192 ? a : a<=240 ? 193+256*(a-193)+i :
                           12481+65536*(a-241)+i;
            try {
                if (rd.getVLDataLength()!=expected || rd.remain_ || expected>918744) return 3;
                ++accepted;
            } catch (std::overflow_error const&) {
                if (expected<=918744) return 4;
                ++rejected;
            }
        }
    }
    if (accepted!=918745) return 5;
    for (int t=1;t<256;++t) for (int f=1;f<256;++f) {
        s.data_.clear();
        s.addFieldID(t,f);
        Bytes model={byte((t<16?t*16:0)+(f<16?f:0))};
        if(t>=16) model.push_back(byte(t));
        if(f>=16) model.push_back(byte(f));
        if(model!=s.data_) return 6;
        s.data_.push_back(77);
        SerialIter rd{s.data_.data(),s.data_.size()};
        int u,g;
        rd.getFieldID(u,g);
        if (t!=u || f!=g || rd.remain_!=1 || rd.get8()!=77) return 7;
    }
    std::cout<<"Length headers accepted "<<accepted<<", rejected "<<rejected
             <<". All 65025 field IDs round-tripped and matched expected bytes.\n";
    if(pinnedQuorum(25,18)!=16) return 8;
    std::cout<<"The extracted quorum expression returns "<<pinnedQuorum(25,18)
             <<" with original 25 and effective 18.\n";
}
